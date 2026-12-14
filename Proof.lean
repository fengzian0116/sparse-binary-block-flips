import Mathlib

open Finset

def pmBits (v : ℕ) : Finset ℕ := (Finset.range 1024).image (fun j => 1024*v+j)
def pmDom (t : Finset ℕ) : Finset ℕ := t.biUnion pmBits
def pmBad (b : Bool) (t : Finset ℕ) : Finset (Finset ℕ) := (pmDom t).powerset.filter (fun W => ¬ ∀ v ∈ t, decide (pmBits v ⊆ W) = b)

theorem pmBits_key {x v : ℕ} (h : x ∈ pmBits v) : x / 1024 = v := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp h
  have hlt := mem_range.mp hj
  omega

theorem pmBits_card (v : ℕ) : (pmBits v).card = 1024 := by
  unfold pmBits
  rw [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h), card_range]

theorem pmDom_card {t : Finset ℕ} (hne : t.Nonempty) (h : t.card ≤ 5) :
    1024 ≤ (pmDom t).card ∧ (pmDom t).card ≤ 5120 := by
  constructor
  · obtain ⟨v, hv⟩ := hne
    have hsub : pmBits v ⊆ pmDom t := subset_biUnion_of_mem pmBits hv
    exact (pmBits_card v).symm.le.trans (card_le_card hsub)
  · unfold pmDom
    refine card_biUnion_le.trans ?_
    simp only [pmBits_card, sum_const, smul_eq_mul]
    omega

/-- For a false target one block must be entirely present. After specifying
that block we need only choose the bits outside it. -/
theorem pmBad_false (t : Finset ℕ) (h : t.card ≤ 5) :
    (pmBad false t).card * 2^1024 ≤ 5 * 2^(pmDom t).card := by
  let family := fun v => ((pmDom t \ pmBits v).powerset).image (fun W => pmBits v ∪ W)
  have hcover : pmBad false t ⊆ t.biUnion family := by
    intro W hW
    obtain ⟨hw, hbad⟩ := mem_filter.mp hW
    have hw' := mem_powerset.mp hw
    push Not at hbad
    obtain ⟨v, hv, htrue⟩ := hbad
    have hsub : pmBits v ⊆ W := by simpa using htrue
    refine mem_biUnion.mpr ⟨v, hv, mem_image.mpr ⟨W \ pmBits v, ?_, union_sdiff_of_subset hsub⟩⟩
    apply mem_powerset.mpr
    intro x hx
    exact mem_sdiff.mpr ⟨hw' (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  have hfamily : ∀ v ∈ t, (family v).card * 2^1024 ≤ 2^(pmDom t).card := by
    intro v hv
    have hsub : pmBits v ⊆ pmDom t := subset_biUnion_of_mem pmBits hv
    have hsplit := card_sdiff_add_card_eq_card hsub
    rw [pmBits_card] at hsplit
    dsimp only [family]
    refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
    rw [card_powerset, ← pow_add, hsplit]
  calc
    _ ≤ (∑ v ∈ t, (family v).card) * 2^1024 :=
      Nat.mul_le_mul_right _ ((card_le_card hcover).trans card_biUnion_le)
    _ = ∑ v ∈ t, (family v).card * 2^1024 := sum_mul _ _ _
    _ ≤ ∑ _v ∈ t, 2^(pmDom t).card := sum_le_sum hfamily
    _ = t.card * 2^(pmDom t).card := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ h

/-- The assignment containing every bit is never bad for a true target. -/
theorem pmBad_true (t : Finset ℕ) :
    (pmBad true t).card + 1 ≤ 2^(pmDom t).card := by
  rw [← card_powerset]
  apply Nat.lt_iff_add_one_le.mp
  apply card_lt_card
  refine ⟨filter_subset _ _, ?_⟩
  intro h
  have hbad := (mem_filter.mp (h (mem_powerset_self (pmDom t)))).2
  apply hbad
  intro v hv
  exact decide_eq_true (show pmBits v ⊆ pmDom t from subset_biUnion_of_mem pmBits hv)

/-- Avoiding every simultaneous bad assignment recovers a complete good block. -/
theorem pmRecover (g : Finset (Finset ℕ)) (b : Bool) (W : Finset ℕ)
    (h : ∀ Z ∈ (g.biUnion pmDom).powerset.filter (fun Z => ∀ t ∈ g, Z ∩ pmDom t ∈ pmBad b t),
      W ∩ g.biUnion pmDom ≠ Z) :
    ∃ t ∈ g, ∀ v ∈ t, decide (pmBits v ⊆ W) = b := by
  by_contra hnone
  apply h (W ∩ g.biUnion pmDom) _ rfl
  refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, ?_⟩
  intro t ht
  refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, ?_⟩
  intro hall
  apply hnone
  refine ⟨t, ht, ?_⟩
  intro v hv
  have hvt : pmBits v ⊆ pmDom t := subset_biUnion_of_mem pmBits hv
  have htg : pmDom t ⊆ g.biUnion pmDom := subset_biUnion_of_mem pmDom ht
  have rel : (pmBits v ⊆ W) ↔ (pmBits v ⊆ W ∩ g.biUnion pmDom ∩ pmDom t) :=
    ⟨fun hW => subset_inter (subset_inter hW (hvt.trans htg)) hvt,
     fun hW => (hW.trans inter_subset_left).trans inter_subset_left⟩
  exact (decide_eq_decide.mpr rel).trans (hall v hv)

theorem pmScaleBit {a : ℝ} {i j k : ℕ}
    (ha : a ≤ 2 ^ i) (hk : i + j ≤ k) :
    a * ((1:ℝ) / 2 ^ k) ≤ 1 / 2 ^ j := by
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  calc
    _ ≤ 2 ^ i * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = (2 : ℝ) ^ (i+j) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk

theorem pmTilt (n : ℕ) (e s : ℝ) (he : 0 ≤ e) (hle : e ≤ s)
    (hs : s ≤ 1 / 2) (hne : n * e ≤ s) :
    (1 + e)^n * (1 - s) ≤ 1 := by
  have hber : 1 - s ≤ (1 - e)^n := by
    have h := one_add_mul_le_pow (by linarith : -2 ≤ -e) n
    rw [← sub_eq_add_neg] at h
    linarith
  calc
    _ ≤ (1+e)^n * (1-e)^n := mul_le_mul_of_nonneg_left hber (by positivity)
    _ = ((1+e)*(1-e))^n := (mul_pow _ _ _).symm
    _ ≤ (1:ℝ)^n := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith))
      (by nlinarith [sq_nonneg e]) n
    _ = 1 := one_pow _

theorem pmTiltBound (p T s w : ℝ) (hp : 0 ≤ p) (hs : s ≤ 1/2)
    (hw : w * (1-s) ≤ 1) (hpt : p ≤ T * (1-s)) :
    p * w ≤ T := by
  apply le_of_mul_le_mul_right _ (show 0 < 1-s by linarith)
  rw [mul_assoc]
  exact (mul_le_of_le_one_right hp hw).trans hpt

theorem pmTiltBoundAux (n B i j k l : ℕ) (hn' : n ≤ 5120) (hi : 3 + (j+1) ≤ i)
    (hk : 13 + l ≤ k) (hl : 1+n ≤ l) (b : Bool)
    (h : if b then B + 1 ≤ 2^n else B * 2^i ≤ 5 * 2^n) :
    (B : ℝ) * ((1 + (1:ℝ)/2^k)/2)^n ≤
      (if b then 1 - (1:ℝ)/2^l else (1:ℝ)/2^j) := by
  let e := (1 : ℝ) / 2^k
  let s := (1 : ℝ) / 2^l
  have hpow : ∀ i j : ℕ, i ≤ j → (1 : ℝ)/2^j ≤ 1/2^i :=
    fun i j hij => one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hij)
  have hs : s ≤ 1 / 2 := by simpa only [pow_one] using hpow 1 l (by omega)
  have he : 0 ≤ e := by unfold e; positivity
  have hne : (n : ℝ) * e ≤ s := by
    have hnR : (n : ℝ) ≤ 5120 := by exact_mod_cast hn'
    exact pmScaleBit (i := 13) (hnR.trans (by norm_num)) hk
  have htilt := pmTilt n e s he (hpow l k (by omega)) hs hne
  rw [div_pow, ← mul_div_assoc, mul_comm (B : ℝ), mul_div_assoc, mul_comm]
  refine pmTiltBound _ _ _ _ (by positivity) hs htilt ?_
  cases b with
  | false =>
    change B * 2^i ≤ 5 * 2^n at h
    have hB : (B : ℝ) / 2^n ≤ 5 / 2^i := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      exact_mod_cast h
    have h5 : (5:ℝ) / 2^i ≤ 1 / 2^(j+1) := by
      rw [← mul_one (5:ℝ), mul_div_assoc]
      exact pmScaleBit (i := 3) (by norm_num) hi
    refine (hB.trans h5).trans ?_
    change (1:ℝ) / 2 ^ (j+1) ≤ ((1:ℝ) / 2^j) * (1-s)
    rw [pow_succ, ← div_div, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  | true =>
    change B + 1 ≤ 2^n at h
    have hB : (B : ℝ) / 2^n + 1 / 2^n ≤ 1 := by
      rw [← add_div, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast h
    have ht : 2*s ≤ (1:ℝ)/2^n :=
      pmScaleBit (i := 1) (by norm_num) hl
    change (B : ℝ) / 2^n ≤ (1-s)*(1-s)
    nlinarith only [hB, ht, sq_nonneg s]

theorem pmFlipWeight (n B : ℕ) (hn : 1024 ≤ n) (hn' : n ≤ 5120) (b : Bool)
    (h : if b then B + 1 ≤ 2^n else B * 2^1024 ≤ 5 * 2^n) :
    (B : ℝ) * ((1 + (1:ℝ)/2^5500)/2)^n ≤
      (if b then 1 - (1:ℝ)/2^5121 else (1:ℝ)/2^512) := by
  exact pmTiltBoundAux n B 1024 512 5500 5121 hn' (by decide) (by decide) (by omega) b h

theorem pmBudgetAux (a b : ℝ) (h : 6*a ≤ b) : a + 2*a ≤ b/2 := by
  linarith

theorem pmFlipBudget :
    (1:ℝ)/2^6000 + 2 * ((1:ℝ)/2^6000) ≤ (1/2^5500)/2 := by
  exact pmBudgetAux _ _ (pmScaleBit (i := 3) (by norm_num) (by decide))

open Finset

def pmJoin (D : Finset ℕ → Finset ℕ) (B : Finset ℕ → Finset (Finset ℕ))
    (g : Finset (Finset ℕ)) :=
  (g.biUnion D).powerset.filter (fun W => ∀ t ∈ g, W ∩ D t ∈ B t)

theorem pmJoin_bound (D : Finset ℕ → Finset ℕ) (B : Finset ℕ → Finset (Finset ℕ))
    (g : Finset (Finset ℕ))
    (h : ∀ t ∈ g, ∀ u ∈ g, t ≠ u → Disjoint (D t) (D u))
    (z r : ℝ) (hz : 0 ≤ z) (hr : 0 ≤ r)
    (hB : ∀ t ∈ g, ((B t).card : ℝ) * z^(D t).card ≤ r) :
    ((pmJoin D B g).card : ℝ) * z^(g.biUnion D).card ≤ r^g.card := by
  induction g using Finset.induction_on with
  | empty => simp [pmJoin]
  | @insert t g ht ih =>
    have hi : t ∈ insert t g := mem_insert_self _ _
    have hsub : g ⊆ insert t g := subset_insert _ _
    have hdis : Disjoint (D t) (g.biUnion D) := by
      rw [disjoint_biUnion_right]
      intro u hu
      exact h t hi u (hsub hu) (fun he => ht (he.symm ▸ hu))
    have hrst := ih (fun a ha b hb => h a (hsub ha) b (hsub hb))
      (fun a ha => hB a (hsub ha))
    -- Each admissible set is determined by its two restrictions.
    have recov (W : Finset ℕ) (hw : W ∈ pmJoin D B (insert t g)) :
        (W ∩ D t) ∪ (W ∩ g.biUnion D) = W := by
      rw [← inter_union_distrib_left, ← biUnion_insert, inter_eq_left]
      exact mem_powerset.mp (mem_filter.mp hw).1
    have hcard : (pmJoin D B (insert t g)).card ≤ (B t).card * (pmJoin D B g).card := by
      rw [← card_product]
      refine card_le_card_of_injOn (fun W => (W ∩ D t, W ∩ g.biUnion D)) ?_ ?_
      · intro W hw
        have hW := (mem_filter.mp hw).2
        refine mem_product.mpr ⟨hW t hi, mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, ?_⟩⟩
        intro u hu
        have hu' : D u ⊆ g.biUnion D := fun _ hN => mem_biUnion.mpr ⟨u, hu, hN⟩
        change (W ∩ g.biUnion D) ∩ D u ∈ B u
        rw [inter_assoc, inter_eq_right.mpr hu']
        exact hW u (hsub hu)
      · intro W hw Y hy hWY
        exact (recov W hw).symm.trans
          ((congrArg (fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2) hWY).trans (recov Y hy))
    have hc : ((pmJoin D B (insert t g)).card : ℝ) ≤
        ((B t).card : ℝ) * (pmJoin D B g).card := by exact_mod_cast hcard
    rw [biUnion_insert, card_union_of_disjoint hdis, pow_add, card_insert_of_notMem ht, pow_succ']
    calc
      _ ≤ (((B t).card : ℝ) * (pmJoin D B g).card) *
          (z^(D t).card * z^(g.biUnion D).card) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ((B t).card * z^(D t).card) * ((pmJoin D B g).card * z^(g.biUnion D).card) := by ring
      _ ≤ _ := mul_le_mul (hB t hi) hrst (by positivity) hr

open Finset

def pmRows (b : Bool) (g : Finset (Finset ℕ)) : Finset (Finset ℕ × Finset ℕ) :=
  (pmJoin pmDom (pmBad b) g).image (fun W => (g.biUnion pmDom,W))

def pmNice (g : Finset (Finset ℕ)) : Prop :=
  g.Nonempty ∧ (∀ t ∈ g, t.Nonempty ∧ t.card ≤ 5) ∧
    ∀ t ∈ g, ∀ u ∈ g, t ≠ u → Disjoint t u

theorem pmUnionCost {α : Type} [DecidableEq α] (s u : Finset α) (P : α → Prop)
    [DecidablePred P] (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ (s ∪ u).filter P, f i ≤ ∑ i ∈ s.filter P, f i + ∑ i ∈ u.filter P, f i := by
  rw [filter_union, ← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => hf i)

theorem pmRowCost (I : Finset (Finset (Finset ℕ))) (b : Bool) (x : ℕ)
    (hI : ∀ g ∈ I, pmNice g) (r : ℝ)
    (hr : (if b then 1-(1:ℝ)/2^5121 else (1:ℝ)/2^512) ≤ r) :
    ∑ i ∈ (I.biUnion (pmRows b)).filter (fun i => x ∈ i.1),
        ((1+(1:ℝ)/2^5500)/2)^i.1.card ≤
      ∑ g ∈ I.filter (fun g => x/1024 ∈ g.biUnion id), r^g.card := by
  let z := (1 + (1:ℝ)/2^5500)/2
  have hz : 0 ≤ z := by unfold z; positivity
  have hr' : 0 ≤ r := by
    refine le_trans ?_ hr
    split
    · exact sub_nonneg.mpr (div_le_self zero_le_one (one_le_pow₀ (by norm_num) (n:=5121)))
    · positivity
  induction I using Finset.induction_on with
  | empty => simp
  | @insert g I hg ih =>
    have h := hI g (mem_insert_self _ _)
    have step := ih (fun u hu => hI u (mem_insert_of_mem hu))
    rw [biUnion_insert]
    conv_rhs => rw [sum_filter, sum_insert hg, ← sum_filter]
    apply le_trans (pmUnionCost (pmRows b g) (I.biUnion (pmRows b)) (fun i => x ∈ i.1)
      (fun i => z^i.1.card) (fun i => pow_nonneg hz _))
    apply add_le_add _ step
    have hem : ∀ p ∈ pmRows b g, p.1 = g.biUnion pmDom := by
      intro p hp
      obtain ⟨W,_,rfl⟩ := mem_image.mp hp
      rfl
    split
    · have hd : ∀ t ∈ g, ∀ u ∈ g, t ≠ u → Disjoint (pmDom t) (pmDom u) := by
        intro t ht u hu htu
        apply disjoint_left.mpr
        intro j hj hj'
        obtain ⟨v,hv,ha⟩ := mem_biUnion.mp hj
        obtain ⟨v',hv',ha'⟩ := mem_biUnion.mp hj'
        have heq := (pmBits_key ha).symm.trans (pmBits_key ha')
        exact disjoint_left.mp (h.2.2 t ht u hu htu) hv (heq.symm ▸ hv')
      have hb : ∀ t ∈ g, ((pmBad b t).card : ℝ)*z^(pmDom t).card ≤ r := by
        intro t ht
        obtain ⟨h1,h2⟩ := h.2.1 t ht
        obtain ⟨hl,hu⟩ := pmDom_card h1 h2
        refine le_trans (pmFlipWeight _ _ hl hu b ?_) hr
        cases b
        · exact pmBad_false t h2
        · exact pmBad_true t
      have hbound := pmJoin_bound pmDom (pmBad b) g hd z r hz hr' hb
      refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ (pmRows b g))
        (fun i _ _ => pow_nonneg hz _)) ?_
      rw [sum_congr (rfl : pmRows b g = pmRows b g)
        (fun i hi => congrArg (fun t : Finset ℕ => z^t.card) (hem i hi)), sum_const, nsmul_eq_mul]
      exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show
        (pmRows b g).card ≤ (pmJoin pmDom (pmBad b) g).card from card_image_le))
        (pow_nonneg hz _)) hbound
    · rename_i hn
      have he : (pmRows b g).filter (fun i => x ∈ i.1) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hi,hx⟩ := mem_filter.mp hi
        rw [hem i hi] at hx
        obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
        obtain ⟨v,hv,hb⟩ := mem_biUnion.mp hxt
        apply hn
        exact mem_biUnion.mpr ⟨t,ht,by rw [pmBits_key hb]; exact hv⟩
      rw [he, sum_empty]

theorem pmRowNE {b : Bool} {I : Finset (Finset (Finset ℕ))}
    {p : Finset ℕ × Finset ℕ} (hp : p ∈ I.biUnion (pmRows b))
    (hI : ∀ g ∈ I, pmNice g) : p.1.Nonempty := by
  obtain ⟨g,hg,hp⟩ := mem_biUnion.mp hp
  obtain ⟨W,_,rfl⟩ := mem_image.mp hp
  obtain ⟨t,ht⟩ := (hI g hg).1
  obtain ⟨hne,hc⟩ := (hI g hg).2.1 t ht
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 1024) (pmDom_card hne hc).1)
  exact ⟨i,mem_biUnion.mpr ⟨t,ht,hi⟩⟩

theorem pmOnePow (n : ℕ) (hn : n ≠ 0) : (1:ℝ)/2^n < 1 :=
    (div_lt_one (pow_pos (by norm_num : (0:ℝ) < 2) n)).mpr
      (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hn)

theorem pmLeHalf (n : ℕ) (hn : 1 ≤ n) : (1:ℝ) / 2^n ≤ 1/2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn)
theorem pmCmp : (1:ℝ)/2^512 ≤ 1-(1:ℝ)/2^5121 := by
      apply (pmLeHalf 512 (by decide)).trans
      exact le_sub_comm.mpr ((pmLeHalf 5121 (by decide)).trans (by norm_num))

theorem pmEta (n : ℕ) (hn : n ≠ 0) : 0 < (1:ℝ)/2^n ∧ (1:ℝ)/2^n < 1 :=
  ⟨by positivity, pmOnePow n hn⟩

theorem pmConstructSparse (p a r l : ℝ)
    (hp : 0 < p ∧ p < 1) (cmp : r ≤ l) (budget : a + 2*a ≤ p/2)
    (hCost : ∀ (I : Finset (Finset (Finset ℕ))) (b : Bool) (x : ℕ)
      (_ : ∀ g ∈ I, pmNice g) (t : ℝ), (if b then l else r) ≤ t →
      ∑ i ∈ (I.biUnion (pmRows b)).filter (fun i => x ∈ i.1), ((1+p)/2)^i.1.card ≤
        ∑ g ∈ I.filter (fun g => x/1024 ∈ g.biUnion id), t^g.card)
    (R A : Finset (Finset (Finset ℕ)))
    (niceR : ∀ g ∈ R, pmNice g) (niceA : ∀ g ∈ A, pmNice g)
    (hR : ∀ v : ℕ, ∑ g ∈ R.filter (fun g => v ∈ g.biUnion id),
      r^g.card ≤ a)
    (hA : ∀ v : ℕ, ∑ g ∈ A.filter (fun g => v ∈ g.biUnion id),
      l^g.card ≤ a) :
    let E := R.biUnion (pmRows false) ∪ (A.biUnion (pmRows false) ∪ A.biUnion (pmRows true))
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (∀ i ∈ E, i.1.Nonempty) ∧
      ∀ v : ℕ, ∑ i ∈ E.filter (fun i => v ∈ i.1), ((1+ε)/2)^i.1.card ≤ ε / 2 := by
  intro E
  refine ⟨p,hp.1,hp.2,?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with hr | ha
    · exact pmRowNE hr niceR
    rcases mem_union.mp ha with hf | ht
    · exact pmRowNE hf niceA
    · exact pmRowNE ht niceA
  · intro x
    let w := fun i : Finset ℕ × Finset ℕ => ((1+p)/2)^i.1.card
    have hpos := hp.1
    have hw : ∀ i, 0 ≤ w i := fun _ => pow_nonneg (by positivity) _
    let P := fun i : Finset ℕ × Finset ℕ => x ∈ i.1
    have hr := (hCost R false x niceR r (le_refl r)).trans (hR (x/1024))
    have hf := (hCost A false x niceA _ cmp).trans (hA (x/1024))
    have ht := (hCost A true x niceA l (le_refl l)).trans (hA (x/1024))
    refine (pmUnionCost _ _ P w hw).trans ?_
    refine (add_le_add hr ((pmUnionCost _ _ P w hw).trans (add_le_add hf ht))).trans ?_
    rw [← two_mul]
    exact budget

theorem pmPackedFlips : (
  let Sparse := fun E : Finset (Finset ℕ × Finset ℕ) =>
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (∀ i ∈ E, i.1.Nonempty) ∧
    ∀ v : ℕ, ∑ i ∈ E.filter (fun i => v ∈ i.1), ((1+ε)/2)^i.1.card ≤ ε / 2
  let Avoid := fun (E : Finset (Finset ℕ × Finset ℕ)) (C : Finset ℕ) =>
    ∀ i ∈ E, C ∩ i.1 ≠ i.2
  let Valid := fun R A : Finset (Finset (Finset ℕ)) =>
    (∀ g ∈ R ∪ A, g.Nonempty ∧ (∀ t ∈ g, t.Nonempty ∧ t.card ≤ 5) ∧
      ∀ t ∈ g, ∀ u ∈ g, t ≠ u → Disjoint t u) ∧
    (∀ v : ℕ, ∑ g ∈ R.filter (fun g => v ∈ g.biUnion id),
      ((1:ℝ)/2^512)^g.card ≤ 1/2^6000) ∧
    (∀ v : ℕ, ∑ g ∈ A.filter (fun g => v ∈ g.biUnion id),
      (1-(1:ℝ)/2^5121)^g.card ≤ 1/2^6000)
  let flip := fun (W : Finset ℕ) (v : ℕ) =>
    decide (((Finset.range 1024).image (fun j => 1024*v+j)) ⊆ W)
  ∀ R A : Finset (Finset (Finset ℕ)), Valid R A →
    ∃ E : Finset (Finset ℕ × Finset ℕ), Sparse E ∧
      ∀ W : Finset ℕ, Avoid E W →
        (∀ g ∈ R, ∃ t ∈ g, ∀ v ∈ t, flip W v = false) ∧
        (∀ g ∈ A, ∀ b : Bool, ∃ t ∈ g, ∀ v ∈ t, flip W v = b)
  ) := by
  intro Sparse Avoid Valid flip R A h
  obtain ⟨hV,hR,hA⟩ := h
  have niceR : ∀ g ∈ R, pmNice g := fun g hg => hV g (mem_union_left _ hg)
  have niceA : ∀ g ∈ A, pmNice g := fun g hg => hV g (mem_union_right _ hg)
  let E := R.biUnion (pmRows false) ∪ (A.biUnion (pmRows false) ∪ A.biUnion (pmRows true))
  refine ⟨E, ?_,?_⟩
  · exact pmConstructSparse ((1:ℝ)/2^5500) ((1:ℝ)/2^6000) ((1:ℝ)/2^512)
      (1-(1:ℝ)/2^5121) (pmEta _ (by decide)) pmCmp pmFlipBudget pmRowCost R A niceR niceA hR hA
  · intro W hw
    have ok (b : Bool) (g : Finset (Finset ℕ)) (hg : pmRows b g ⊆ E) :
        ∃ t ∈ g, ∀ v ∈ t, decide (pmBits v ⊆ W) = b := by
      apply pmRecover g b W
      intro Z hZ
      exact hw (g.biUnion pmDom,Z) (hg (mem_image.mpr ⟨Z,hZ,rfl⟩))
    constructor
    · intro g hg
      apply ok false g
      exact fun _ h => mem_union_left _ (mem_biUnion.mpr ⟨g,hg,h⟩)
    · intro g hg b
      apply ok b g
      intro i hi
      apply mem_union_right
      cases b
      · exact mem_union_left _ (mem_biUnion.mpr ⟨g,hg,hi⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨g,hg,hi⟩)

theorem main_result : let Sparse := fun E : Finset (Finset ℕ × Finset ℕ) =>
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (∀ i ∈ E, i.1.Nonempty) ∧
  ∀ v : ℕ, ∑ i ∈ E.filter (fun i => v ∈ i.1), ((1+ε)/2)^i.1.card ≤ ε / 2
let Avoid := fun (E : Finset (Finset ℕ × Finset ℕ)) (C : Finset ℕ) =>
  ∀ i ∈ E, C ∩ i.1 ≠ i.2
let Valid := fun R A : Finset (Finset (Finset ℕ)) =>
  (∀ g ∈ R ∪ A, g.Nonempty ∧ (∀ t ∈ g, t.Nonempty ∧ t.card ≤ 5) ∧
    ∀ t ∈ g, ∀ u ∈ g, t ≠ u → Disjoint t u) ∧
  (∀ v : ℕ, ∑ g ∈ R.filter (fun g => v ∈ g.biUnion id),
    ((1:ℝ)/2^512)^g.card ≤ 1/2^6000) ∧
  (∀ v : ℕ, ∑ g ∈ A.filter (fun g => v ∈ g.biUnion id),
    (1-(1:ℝ)/2^5121)^g.card ≤ 1/2^6000)
let flip := fun (W : Finset ℕ) (v : ℕ) =>
  decide (((Finset.range 1024).image (fun j => 1024*v+j)) ⊆ W)
∀ R A : Finset (Finset (Finset ℕ)), Valid R A →
  ∃ E : Finset (Finset ℕ × Finset ℕ), Sparse E ∧
    ∀ W : Finset ℕ, Avoid E W →
      (∀ g ∈ R, ∃ t ∈ g, ∀ v ∈ t, flip W v = false) ∧
      (∀ g ∈ A, ∀ b : Bool, ∃ t ∈ g, ∀ v ∈ t, flip W v = b) :=
by
  exact pmPackedFlips

#print axioms main_result

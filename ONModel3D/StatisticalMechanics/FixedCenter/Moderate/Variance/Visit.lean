module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Reading
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Test

/-! The expected cost of one visit in terms of the prediction error and the two tails,
research/critical-state/work/moderate.md, section 五. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance

open MeasureTheory LeeYang PhaseDiagram

variable {N : ℕ+} {a b c : Fin N} {hab : a ≠ b} {β : ℝ} {k : ℕ} {s h p t l L q K q' K' : ℝ}
  (e : Fin (Fintype.card (DyadicTorus k)) ≃ DyadicTorus k)
  (n : Fin (Fintype.card (DyadicTorus k)))

/-- The prediction of `F` before the visit `n`. -/
def guess (hab : a ≠ b) (β s h l : ℝ) (F : (Vertex (DyadicTorus k) → Spin N) → ℝ)
    (ω : DyadicTorus k → Bool) (σ : Vertex (DyadicTorus k) → Spin N) : ℝ :=
  look hab (dyadicAction β a b k s h) F
    (visited hab (dyadicAction β a b k s h) e l ω σ n) σ

theorem tame_guess {F : (Vertex (DyadicTorus k) → Spin N) → ℝ} (hF : Continuous F)
    (ω : DyadicTorus k → Bool) : Tame (guess e n hab β s h l F ω) :=
  tame_look hab (continuous_dyadic β a b k s h) hF
    (Record.levels_visited hab e l ω (continuous_dyadic β a b k s h) n)

theorem mean_guess {F : (Vertex (DyadicTorus k) → Spin N) → ℝ} (hF : Continuous F)
    (ω : DyadicTorus k → Bool) :
    mean (dyadicAction β a b k s h) (guess e n hab β s h l F ω) =
      mean (dyadicAction β a b k s h) F :=
  Record.mean_adapted hab (continuous_dyadic β a b k s h) hF
    (Record.adapted_visited hab e l ω n)
    (Record.levels_visited hab e l ω (continuous_dyadic β a b k s h) n)

/-- The tail of the prediction at the lattice spin of the visited pendant. -/
def tail (hab : a ≠ b) (β s h l r : ℝ) (ω : DyadicTorus k → Bool)
    (σ : Vertex (DyadicTorus k) → Spin N) : ℝ :=
  if r ≤ |guess e n hab β s h l (coordinate (.inl (e n)) a) ω σ -
    mean (dyadicAction β a b k s h) (coordinate (.inl (e n)) a)| then 1 else 0

theorem tame_tail (r : ℝ) (ω : DyadicTorus k → Bool) : Tame (tail e n hab β s h l r ω) :=
  tame_test (measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((tame_guess e n (continuous_coordinate _ a) ω).1.sub_const _)))

variable (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1) (hp : 0 < p)
  (ht : 0 < t) (hht : h = t * p) (hl : l = t ^ (1/3 : ℝ))
  (hM : 0 < level β a b k s h) (hlM : l ≤ level β a b k s h / 2)
  (hL : 2 * level β a b k s h ≤ L) (hq : 0 < q) (hg : 8 * (K * (h + s)) ≤ level β a b k s h)
  (hA : ∀ (S : Finset (Vertex (DyadicTorus k))) (x : DyadicTorus k), .inr x ∉ S → ∀ σ,
    |look hab (dyadicAction β a b k s h) (coordinate (.inr x) a) S σ -
      q * look hab (dyadicAction β a b k s h) (coordinate (.inl x) a) S σ| ≤ K * (h + s))
  (hC : ∀ (S : Finset (Vertex (DyadicTorus k))) (x : DyadicTorus k), .inr x ∉ S → ∀ σ,
    |look hab (dyadicAction β a b k s h) (coordinate (.inr x) c) S σ -
      q' * look hab (dyadicAction β a b k s h) (coordinate (.inl x) c) S σ| ≤ K' * (h + s))
  (hD : DefectBound hab β c)
include hs hs1 hh hh1 hp ht hht hl hM hlM hL hq hg hA hC hD

/-- The cost of one visit at every configuration. -/
theorem visit_cost_le (ω : DyadicTorus k → Bool) (σ : Vertex (DyadicTorus k) → Spin N) :
    h * cost h p l (guess e n hab β s h l (coordinate (.inr (e n)) a) ω σ)
        (guess e n hab β s h l
          (fun η => coordinate (.inr (e n)) a η * coordinate (.inr (e n)) c η) ω σ) ≤
      4 * t / level β a b k s h ^ 2 + t + 8 * L * (K' * (h + s)) ^ 2 +
        t ^ (1/3 : ℝ) * tail e n hab β s h l (grip q * level β a b k s h) ω σ +
        2 * L * guess e n hab β s h l
          (fun η => (η (.inr (e n))).val b ^ 2 - (η (.inr (e n))).val c ^ 2) ω σ +
        8 * L * q' ^ 2 * guess e n hab β s h l (coordinate (.inl (e n)) c) ω σ ^ 2 +
        6 * tail e n hab β s h l (grip q * L) ω σ := by
  have hH := continuous_dyadic β a b k s h
  have hu := visited_unread hab (H := dyadicAction β a b k s h) e l ω σ n
  have hL0 : 0 ≤ L := by linarith
  have hle (v : Vertex (DyadicTorus k)) (j : Fin N) :
      |guess e n hab β s h l (coordinate v j) ω σ| ≤ 1 :=
    Record.abs_look_le hab hH (continuous_coordinate v j) (abs_coordinate_le v j) σ
  obtain ⟨hx, hz, hd⟩ := hD k s h hs hs1 hh hh1 _ (e n) hu σ
  have hm : |level β a b k s h -
      q * mean (dyadicAction β a b k s h) (coordinate (.inl (e n)) a)| ≤ K * (h + s) := by
    have h1 := hA ∅ (e n) (Finset.notMem_empty _) σ
    rw [look_empty hab hH (continuous_coordinate _ a),
      look_empty hab hH (continuous_coordinate _ a)] at h1
    have h2 : mean (dyadicAction β a b k s h) (coordinate (.inr (e n)) a) =
        level β a b k s h :=
      Compare.mean_pendant_site β (dyadicProjection k) s h a b (e n) fun s => s.val a
    rwa [h2] at h1
  have hxA := hA _ (e n) hu σ
  have hyC := hC _ (e n) hu σ
  have hw : |guess e n hab β s h l
      (fun η => (η (.inr (e n))).val b ^ 2 - (η (.inr (e n))).val c ^ 2) ω σ| ≤ 1 := by
    refine Record.abs_look_le hab hH (((continuous_coordinate _ b).pow 2).sub
      ((continuous_coordinate _ c).pow 2)) (fun η => ?_) σ
    change |(η (.inr (e n))).val b ^ 2 - (η (.inr (e n))).val c ^ 2| ≤ 1
    have h1 := (sq_le_one_iff_abs_le_one _).mpr (abs_coordinate_le (.inr (e n)) b η)
    have h2 := (sq_le_one_iff_abs_le_one _).mpr (abs_coordinate_le (.inr (e n)) c η)
    have h3 := sq_nonneg (coordinate (.inr (e n)) b η)
    have h4 := sq_nonneg (coordinate (.inr (e n)) c η)
    rw [abs_le]
    unfold coordinate at h1 h2 h3 h4
    constructor <;> linarith
  have hy2 := (sq_le_one_iff_abs_le_one _).mpr (hle (.inr (e n)) c)
  have h5 := small_test hq hm hxA hg
  have h6 := large_test hq hm hxA hg hL
  have h7 := cost_le (L := L) ht hp hht hl hM hlM hL0 hx ((abs_le.mp (hle _ a)).2) hz
    (by unfold defect; unfold guess at hw hy2; linarith [(abs_le.mp hw).2]) hd
  have h8 : 0 ≤ t ^ (1/3 : ℝ) := Real.rpow_nonneg ht.le _
  have h9 : defect hab β c k s h (visited hab (dyadicAction β a b k s h) e l ω σ n) (e n) σ ≤
      guess e n hab β s h l
          (fun η => (η (.inr (e n))).val b ^ 2 - (η (.inr (e n))).val c ^ 2) ω σ +
        4 * q' ^ 2 * guess e n hab β s h l (coordinate (.inl (e n)) c) ω σ ^ 2 +
          4 * (K' * (h + s)) ^ 2 := by
    have h1 := sq_le_sq' (abs_le.mp hyC).1 (abs_le.mp hyC).2
    unfold defect guess
    nlinarith [sq_nonneg (look hab (dyadicAction β a b k s h) (coordinate (.inr (e n)) c)
      (visited hab (dyadicAction β a b k s h) e l ω σ n) σ -
        2 * q' * look hab (dyadicAction β a b k s h) (coordinate (.inl (e n)) c)
          (visited hab (dyadicAction β a b k s h) e l ω σ n) σ)]
  refine h7.trans ?_
  have h10 := mul_le_mul_of_nonneg_left h5 h8
  have h11 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ 2 * L)
  unfold tail
  unfold guess at h11 ⊢
  linarith

/-- The expected cost of one visit. -/
theorem visit_le (hp1 : p ≤ 1) {W B P₁ P₂ : ℝ}
    (hW : mean (dyadicAction β a b k s h)
      (fun σ => (σ (.inr 0)).val b ^ 2 - (σ (.inr 0)).val c ^ 2) ≤ W)
    (hB : chance p (dyadicAction β a b k s h)
      (fun ω σ => guess e n hab β s h l (coordinate (.inl (e n)) c) ω σ ^ 2) ≤ B)
    (h₁ : chance p (dyadicAction β a b k s h)
      (tail e n hab β s h l (grip q * level β a b k s h)) ≤ P₁)
    (h₂ : chance p (dyadicAction β a b k s h) (tail e n hab β s h l (grip q * L)) ≤ P₂) :
    h * chance p (dyadicAction β a b k s h) (fun ω σ =>
      cost h p l (guess e n hab β s h l (coordinate (.inr (e n)) a) ω σ)
        (guess e n hab β s h l
          (fun η => coordinate (.inr (e n)) a η * coordinate (.inr (e n)) c η) ω σ)) ≤
      4 * t / level β a b k s h ^ 2 + t + 8 * L * (K' * (h + s)) ^ 2 + t ^ (1/3 : ℝ) * P₁ +
        2 * L * W + 8 * L * q' ^ 2 * B + 6 * P₂ := by
  have hH := continuous_dyadic β a b k s h
  have hL0 : 0 ≤ L := by linarith
  let D (σ : Vertex (DyadicTorus k) → Spin N) : ℝ :=
    (σ (.inr (e n))).val b ^ 2 - (σ (.inr (e n))).val c ^ 2
  have hDc : Continuous D := ((continuous_coordinate _ b).pow 2).sub
    ((continuous_coordinate _ c).pow 2)
  have t0 (ω : DyadicTorus k → Bool) := tame_const (I := Vertex (DyadicTorus k)) (N := N)
    (4 * t / level β a b k s h ^ 2 + t + 8 * L * (K' * (h + s)) ^ 2)
  have t1 (ω : DyadicTorus k → Bool) := (tame_tail (β := β) (hab := hab) (s := s) (h := h)
    (l := l) e n (grip q * level β a b k s h) ω).const_mul (t ^ (1/3 : ℝ))
  have t2 (ω : DyadicTorus k → Bool) := (tame_guess (β := β) (hab := hab) (s := s) (h := h)
    (l := l) e n hDc ω).const_mul (2 * L)
  have t3 (ω : DyadicTorus k → Bool) := (tame_guess (β := β) (hab := hab) (s := s) (h := h)
    (l := l) e n (continuous_coordinate (.inl (e n)) c) ω).sq.const_mul (8 * L * q' ^ 2)
  have t4 (ω : DyadicTorus k → Bool) := (tame_tail (β := β) (hab := hab) (s := s) (h := h)
    (l := l) e n (grip q * L) ω).const_mul 6
  have d1 (ω : DyadicTorus k → Bool) := (t0 ω).add (t1 ω)
  have d2 (ω : DyadicTorus k → Bool) := (d1 ω).add (t2 ω)
  have d3 (ω : DyadicTorus k → Bool) := (d2 ω).add (t3 ω)
  have d4 (ω : DyadicTorus k → Bool) := (d3 ω).add (t4 ω)
  have hle := visit_cost_le e n hs hs1 hh hh1 hp ht hht hl hM hlM hL hq hg hA hC hD
  have tc (ω : DyadicTorus k → Bool) : Tame fun σ => h *
      cost h p l (guess e n hab β s h l (coordinate (.inr (e n)) a) ω σ)
        (guess e n hab β s h l
          (fun η => coordinate (.inr (e n)) a η * coordinate (.inr (e n)) c η) ω σ) := by
    obtain ⟨M, hM'⟩ := (d4 ω).2
    refine ⟨(measurable_cost h p l (tame_guess e n (continuous_coordinate _ a) ω).1
      (tame_guess e n ((continuous_coordinate _ a).mul
        (continuous_coordinate _ c)) ω).1).const_mul h, M, fun σ => ?_⟩
    refine (abs_of_nonneg (mul_nonneg hh.le (cost_nonneg hh hp ?_))).trans_le
      ((hle ω σ).trans ((le_abs_self _).trans (hM' σ)))
    exact (hD k s h hs hs1 hh hh1 _ (e n) (visited_unread hab e l ω σ n) σ).1
  have hmean : chance p (dyadicAction β a b k s h) (guess e n hab β s h l D) ≤ W := by
    rw [chance_const (fun ω => mean_guess e n hDc ω) rfl]
    exact (Compare.mean_pendant_site β (dyadicProjection k) s h a b (e n)
      fun s => s.val b ^ 2 - s.val c ^ 2).trans_le hW
  rw [← chance_const_mul]
  refine (chance_mono hp.le hp1 hH tc d4 hle).trans ?_
  rw [chance_add hH d3 t4, chance_add hH d2 t3, chance_add hH d1 t2, chance_add hH t0 t1,
    chance_const_mul, chance_const_mul, chance_const_mul, chance_const_mul,
    chance_const (fun _ => rfl) (LayerBridge.Capacity.mean_const hH _)]
  have h8 : 0 ≤ t ^ (1/3 : ℝ) := Real.rpow_nonneg ht.le _
  gcongr

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance
end

module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Reflect

/-! The reflected square of the current tested by a curl on one side of a coordinate
plane is the inner product of two tests with disjoint supports, hence zero. By
reflected Cauchy–Schwarz the curl has zero mean against all products of fields on
the other side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System

open QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase.Wick
open QuantumFieldTheory.SpinField.Critical (RealTest)

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m : ℝ} (S : System 𝒜 κ c m) {n : ℕ}

theorem dot_zero_of_disjoint {u v : Fin 3 → RealTest} (h : ∀ i y, u i y * v i y = 0) :
    dot u v = 0 := by
  simp only [dot, h, MeasureTheory.integral_zero, Finset.sum_const_zero]

/-- Reflected Cauchy–Schwarz for one test with zero reflected square. -/
theorem mean_eq_zero_of_null (w : Normal) {d : Test} (hd : Compact d)
    (hp : ∀ b y, w.level y ≤ 0 → d b y = 0) {v : Fin n → Test} (hv : ∀ i, Compact (v i))
    (hq : ∀ i b y, w.level y ≤ 0 → v i b y = 0)
    (h0 : S.mean (S.field d * S.field (flip w d)) = 0) :
    S.mean (S.field (flip w d) * ∏ i, S.field (v i)) = 0 := by
  let u : Fin (n+1) → Test := Fin.cons d v
  have hu : ∀ i, Compact (u i) := Fin.cases hd hv
  have hup : ∀ i b y, w.level y ≤ 0 → u i b y = 0 := Fin.cases hp hq
  let a : Finset (Fin (n+1)) := {0}
  let b : Finset (Fin (n+1)) := Finset.univ.image Fin.succ
  have ha (F : Test → 𝒜) : ∏ i ∈ a, F (u i) = F d := by simp [a, u]
  have hb (F : Test → 𝒜) : ∏ i ∈ b, F (u i) = ∏ i, F (v i) := by
    rw [Finset.prod_image fun i _ j _ h => Fin.succ_injective n h]
    rfl
  let X := S.mean (S.field (flip w d) * ∏ i, S.field (v i))
  let Y := S.mean ((∏ i, S.field (v i)) * ∏ i, S.field (flip w (v i)))
  have hs : S.mean ((∏ i, S.field (v i)) * S.field (flip w d)) = X := by rw [mul_comm]
  have ht : S.mean (S.field d * ∏ i, S.field (flip w (v i))) = X := by
    have h := S.mirror_mul w a b hu hu
    rw [ha fun v => S.field (flip w v), hb fun v => S.field (flip w v), ha S.field,
      hb S.field] at h
    have h' := S.mirror_mul w a b (fun i => (hu i).flip w) hu
    simp only [flip_flip] at h'
    rw [ha S.field, hb fun v => S.field (flip w v), ha fun v => S.field (flip w v),
      hb S.field] at h'
    exact h'
  have h (t : ℝ) : 0 ≤ t * (2 * X) + Y := by
    have h1 := S.positive w Bool (fun j => cond j t 1) (fun j => cond j a b) (fun _ => u)
      (fun _ => hu) fun _ => hup
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at h1
    rw [ha S.field, hb S.field, ha fun v => S.field (flip w v),
      hb fun v => S.field (flip w v), h0, hs, ht] at h1
    linarith only [h1]
  by_contra hx
  have hx' : X ≠ 0 := hx
  have h2 := h (-(Y + 1) / (2 * X))
  rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hx')] at h2
  linarith only [h2]

/-- A coordinate plane separates the curl from all other tests. -/
theorem mean_eq_zero_of_side {h : Fin 3 → RealTest} (hh : Compact h)
    (h1 : ∀ i (y : Point 2), 0 ≤ y 0 → curl h i y = 0) (hc : Compact (curl h))
    {v : Fin n → Test} (hv : ∀ i, Compact (v i))
    (h2 : ∀ i b (y : Point 2), y 0 ≤ 0 → v i b y = 0) :
    S.mean (S.field (cur (curl h)) * ∏ i, S.field (v i)) = 0 := by
  let w := Normal.axis 0
  have hc' : Compact (cur (curl h)) := by
    intro a
    cases a with
    | none =>
      change HasCompactSupport ((0 : RealTest) : Point 2 → ℝ)
      rw [show ((0 : RealTest) : Point 2 → ℝ) = 0 from rfl]
      exact HasCompactSupport.zero
    | some i => exact hc i
  let d := flip w (cur (curl h))
  have hf : flip w d = cur (curl h) := flip_flip w _
  have hl (y : Point 2) (hy : w.level y ≤ 0) : 0 ≤ (w.mirror.reflect y) 0 := by
    have := w.level_flip y
    change (w.mirror.reflect y) 0 = -(y 0) at this
    rw [this]
    exact neg_nonneg.mpr hy
  have hd (b y) (hy : w.level y ≤ 0) : d b y = 0 := by
    cases b with
    | none => rfl
    | some i =>
      rw [flip_some_apply]
      exact Finset.sum_eq_zero fun j _ => by
        rw [cur_some, h1 j _ (hl y hy), mul_zero]
  have he : d = cur fun i => d (some i) := by
    funext a
    cases a with
    | none =>
      ext y
      rfl
    | some i => rfl
  have h0 : S.mean (S.field d * S.field (flip w d)) = 0 := by
    rw [hf, mul_comm, he, S.transverse h _ hh fun i => (hc'.flip w) (some i),
      dot_zero_of_disjoint, mul_zero]
    intro i y
    rcases le_total 0 (y 0) with hy | hy
    · rw [h1 i y hy, zero_mul]
    · rw [hd (some i) y hy, mul_zero]
  rw [← hf]
  exact S.mean_eq_zero_of_null w (hc'.flip w) hd hv (fun i b y hy => h2 i b y hy) h0

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System
end

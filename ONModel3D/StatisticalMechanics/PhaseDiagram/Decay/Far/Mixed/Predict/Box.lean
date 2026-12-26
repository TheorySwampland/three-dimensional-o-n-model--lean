module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Predict.Phase
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Reduction

/-! The traceless difference on the smaller box is extended by zero across the
observed box. Its pairing with two remote legs is small by the orthogonal
complement domination and the bounds on the squared predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

open Constant (gap2 gapKernel gap_parts gap_square gapKernel_symm quad_scale)
open Ratio (relative)
open Combine (IsShell)
open Backward (Paired)
open scoped InnerProductSpace

variable {Q m n w : ℕ} {u t ε C : ℝ} {W : Window}

/-- The observed quadratic kernel, zero outside the smaller box. -/
def extend (B : Finset Site) (c : Site → Site → ℝ) (x y : Site) : ℝ :=
  if x ∈ B ∧ y ∈ B then c x y else 0

theorem extend_symmetric (B : Finset Site) {c : Site → Site → ℝ} (hc : ∀ x y, c x y = c y x)
    (x y : Site) : extend B c x y = extend B c y x := by
  simp only [extend, hc x y, and_comm]

theorem quad_extend {B T : Finset Site} (h : B ⊆ T) (c : Site → Site → ℝ)
    (e f : SpinSpace N) (σ : SpinConfiguration N) :
    quad T (extend B c) e f σ = quad B c e f σ := by
  refine Eq.trans (sum_subset h (f := fun x => ∑ y ∈ T, extend B c x y *
    (⟪e, (σ x).val⟫_ℝ * ⟪f, (σ y).val⟫_ℝ)) (fun x _ hx => by simp [extend, hx])).symm ?_
  refine sum_congr rfl fun x hx => ?_
  refine Eq.trans (sum_subset h (f := fun y => extend B c x y *
    (⟪e, (σ x).val⟫_ℝ * ⟪f, (σ y).val⟫_ℝ)) (fun y _ hy => by simp [extend, hy])).symm ?_
  exact sum_congr rfl fun y hy => by rw [extend, ite_eq_left ⟨hx, hy⟩]

theorem shell_outside (hn : m + 6 ≤ n) (hW : IsShell i j ν (1 / 16) (1 / 8) C (2 ^ n) W)
    (x : Site) (hx : x ∈ W.support) : x ∉ box (2 ^ m) := by
  intro hm
  have h1 := (hW.support _ (Finsupp.mem_support_iff.mp hx)).1
  have h2 := h1.trans (norm_point_le (R := 2 ^ n) (by positivity) hm)
  push_cast at h2
  rw [le_div_iff₀ (by positivity)] at h2
  have h3 : (2:ℝ) ^ (m + 6) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  rw [pow_add] at h3
  linarith [show (0:ℝ) < 2 ^ m by positivity]

/-- The complex difference at the dimensionless strength `t`. -/
def gap (i j : Fin N) (m w : ℕ) (u t : ℝ) (σ : SpinConfiguration N) : ℂ :=
  ((t * 2 ^ m : ℝ) : ℂ) * gap2 i j m w u σ

theorem gap_field (h : BoundaryState β ν) (hij : i ≠ j) (hQ : 1 ≤ Q) (ht : 0 < t)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∫ σ, ‖gap2 i j m w u σ‖ ^ 2 ∂ν.toMeasure ≤ (2 * δ / t) ^ 2 / 4 ^ m) :
    ∃ c : Site → Site → ℝ, (∀ x y, c x y = c y x) ∧
      (∀ σ, (gap i j m w u t σ).re =
        quad (box (2 ^ (m + Q))) c (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) σ -
        quad (box (2 ^ (m + Q))) c (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) σ) ∧
      ∀ e f : SpinSpace N, ‖e‖ = 1 → ‖f‖ = 1 → ⟪e, f⟫_ℝ = 0 →
        ∫ σ, quad (box (2 ^ (m + Q))) c e f σ ^ 2 ∂ν.toMeasure ≤ δ ^ 2 := by
  let B := box (2 ^ (m + 1))
  have hb : B ⊆ box (2 ^ (m + Q)) := Ratio.box_mono (Nat.pow_le_pow_right two_pos (by omega))
  let c (x y) := (t * 2 ^ m) * gapKernel m w u x y
  refine ⟨extend B c, extend_symmetric _ (fun x y => by simp only [c, gapKernel_symm m w u x y]),
    fun σ => ?_, fun e f he hf hef => ?_⟩
  · simp only [quad_extend hb, c, quad_scale, gap, Complex.re_ofReal_mul, ← mul_sub]
    exact congrArg (_ * ·) (gap_parts m w u σ).1
  · have h1 := (gap_square (Growth.reflected h).2.1 hij m w u he hf hef).trans hgap
    simp only [quad_extend hb, c, quad_scale, mul_pow]
    rw [integral_const_mul]
    calc _ ≤ (t ^ 2 * (2 ^ m) ^ 2) * ((2 * δ / t) ^ 2 / 4 ^ m / 4) :=
          mul_le_mul_of_nonneg_left (by simp only [B]; linarith) (by positivity)
      _ = _ := by
          rw [show (4:ℝ) ^ m = (2 ^ m) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
          field_simp
          norm_num

/-- At fixed strength the signed measure of the two far legs is small on tests
bounded by the difference of the double labels. -/
theorem gap_bound (hN : 3 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hr : Replace i j ν) (C : ℝ) (hQ : 1 ≤ Q) (ht : 0 < t)
    (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, Paired i j ν fun m n => ∀ W,
      IsShell i j ν (1 / 16) (1 / 8) C (2 ^ n) W →
        RealBound ν (2 ^ (m + Q)) (gap i j m w (relative i j ν m) t)
          (fun σ => window i j W σ ^ 2) (ε * 2 ^ m) := by
  obtain ⟨D, hD, hdom⟩ := domination hN h hij
  let η := ε / ((D + 1) * 2 ^ Q)
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, M, a, hM⟩ := shell_weight (by omega) h hij hq C hη
  obtain ⟨w₀, _, hr⟩ := hr ((2 * δ / t) ^ 2) (by positivity)
  refine ⟨w₀, fun w hw => ?_⟩
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hr w hw)
  refine ⟨1, one_pos, 1, one_pos, M + Q + 6, a + b, fun m hm n hn _ _ W hW => ?_⟩
  have hgap : ∫ σ, ‖gap2 i j m w (relative i j ν m) σ‖ ^ 2 ∂ν.toMeasure ≤
      (2 * δ / t) ^ 2 / 4 ^ m := by
    simpa only [gap2, Constant.leaf_window] using hb m (by omega)
  obtain ⟨c, hc, h1, h2⟩ := gap_field h hij hQ ht hδ hgap
  intro G hG hl hle
  have h3 := hdom (2 ^ (m + Q)) c G W W (η * 2 ^ (m + Q)) hc hG hl hW.nonneg hW.nonneg
    (shell_outside (by omega) hW) (shell_outside (by omega) hW)
    (fun σ => by rw [← h1 σ]; exact hle σ) fun e f k he hf hef =>
      hM (m + Q) (by omega) n (by omega) W hW _ (Constant.continuous_quad _ _ e f)
        (h2 e f he hf hef) k
  simp only [sq]
  refine h3.trans ?_
  calc _ ≤ (D + 1) * (η * 2 ^ (m + Q)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [pow_add]; simp only [η]; field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end

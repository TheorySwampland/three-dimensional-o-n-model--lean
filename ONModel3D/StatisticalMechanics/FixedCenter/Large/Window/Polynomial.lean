module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Taylor
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Field

/-! The variance bound for finite waves follows from the bound for visible
polynomials, center-kernel/projection.md, (1), with the potential of
uniform-phase-diagram/center/transport.md, (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open MeasureTheory Filter LeeYang LayerBridge.Capacity PhaseDiagram
open scoped Topology
open Projection (Poly ev visible continuous_ev)
open Response (tilt continuous_tilt)

variable {N : ℕ+} {T : Type} [Fintype T] {i j e a : Fin N}

/-- The variance bound for visible polynomials in a field along `e`, where the
coordinates `e` and `a` are hidden. -/
def PolynomialVariance [AddCommGroup T] (β : ℝ) (p : Site →+ T) (e a : Fin N) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ B F : Poly T N, B ∈ visible T e a → F ∈ visible T e a →
    (∀ (σ : T → Spin N) (d : T × Fin N → ℝ),
      |∑ x, ∑ y, d x * d y * ev (MvPolynomial.pderiv y (MvPolynomial.pderiv x B)) σ| ≤
        h / 4 * ∑ x, d x ^ 2) →
    covariance (fun σ => tilt β p e h σ + ev B σ) (ev F) (ev F) ≤
      2 / h * mean (fun σ => tilt β p e h σ + ev B σ)
        (fun σ => ∑ x, ev (MvPolynomial.pderiv x F) σ ^ 2)

/-- Means converge under pointwise convergence with uniform bounds. -/
theorem tendsto_mean {I : Type*} [Fintype I] {H F : (I → Spin N) → ℝ}
    {Hs Fs : ℕ → (I → Spin N) → ℝ} (hHs : ∀ n, Continuous (Hs n)) (hFs : ∀ n, Continuous (Fs n))
    (hH : Continuous H) {M K : ℝ} (hM : ∀ n σ, |Hs n σ| ≤ M) (hK : ∀ n σ, |Fs n σ| ≤ K)
    (h1 : ∀ σ, Tendsto (fun n => Hs n σ) atTop (𝓝 (H σ)))
    (h2 : ∀ σ, Tendsto (fun n => Fs n σ) atTop (𝓝 (F σ))) :
    Tendsto (fun n => mean (Hs n) (Fs n)) atTop (𝓝 (mean H F)) := by
  have ha : Tendsto (fun n => ∫ σ, Fs n σ * Real.exp (Hs n σ) ∂prior I N) atTop
      (𝓝 (∫ σ, F σ * Real.exp (H σ) ∂prior I N)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K * Real.exp M)
      (fun n => ((hFs n).mul (hHs n).rexp).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun σ => ?_) (.of_forall fun σ =>
        (h2 σ).mul ((Real.continuous_exp.tendsto _).comp (h1 σ)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hK n σ) (Real.exp_le_exp.mpr ((le_abs_self _).trans (hM n σ)))
      (Real.exp_pos _).le ((abs_nonneg _).trans (hK n σ))
  have hb : Tendsto (fun n => partition (Hs n)) atTop (𝓝 (partition H)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp M)
      (fun n => (hHs n).rexp.aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun σ => ?_) (.of_forall fun σ =>
        (Real.continuous_exp.tendsto _).comp (h1 σ))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hM n σ))
  exact ha.div hb (LeeYang.partition_pos hH).ne'

variable [DecidableEq T]

namespace Wave

variable (w : Wave (T × Fin 2))

/-- The derivative of the reading along a spin coordinate. -/
def jet (i j : Fin N) (x : T × Fin N) (σ : T → Spin N) : ℝ :=
  carry i j (fun y => (w.slope y).value (plane i j σ)) x

def jetJet (i j : Fin N) (x z : T × Fin N) (σ : T → Spin N) : ℝ :=
  carry i j (fun y => carry i j (fun l => ((w.slope y).slope l).value (plane i j σ)) z) x

theorem carry_sum {κ : Type*} (S : Finset κ) (g : κ → T × Fin 2 → ℝ) (c : κ → ℝ)
    (x : T × Fin N) : carry i j (fun y => ∑ m ∈ S, c m * g m y) x =
      ∑ m ∈ S, c m * carry i j (g m) x := by
  simp only [carry, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rfl
  · simp

theorem jet_eq (x : T × Fin N) (σ : T → Spin N) : w.jet i j x σ =
    ∑ m, w.coeff m * carry i j (w.freq m) x * -Real.sin (w.angle m (plane i j σ)) := by
  have h (y : T × Fin 2) : (w.slope y).value (plane i j σ) =
      ∑ m, w.coeff m * -Real.sin (w.angle m (plane i j σ)) * w.freq m y := by
    rw [slope_value, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [jet, h]
  rw [carry_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq T] in
theorem slope_slope_eq (y l : T × Fin 2) (u : T × Fin 2 → ℝ) : ((w.slope y).slope l).value u =
    ∑ m, w.coeff m * -Real.cos (w.angle m u) * w.freq m y * w.freq m l := by
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : ((w.slope y).slope l).angle m u = w.angle m u + Real.pi := by
    simp only [slope, angle]
    ring
  rw [h, Real.cos_add_pi]
  simp only [slope]
  ring

theorem jetJet_eq (x z : T × Fin N) (σ : T → Spin N) : w.jetJet i j x z σ =
    ∑ m, w.coeff m * carry i j (w.freq m) x * carry i j (w.freq m) z *
      -Real.cos (w.angle m (plane i j σ)) := by
  simp only [jetJet, slope_slope_eq, carry_sum]
  have h (y : T × Fin 2) : ∑ m, w.coeff m * -Real.cos (w.angle m (plane i j σ)) * w.freq m y *
      carry i j (w.freq m) z = ∑ m, w.coeff m * -Real.cos (w.angle m (plane i j σ)) *
        carry i j (w.freq m) z * w.freq m y := Finset.sum_congr rfl fun _ _ => by ring
  simp only [h]
  rw [carry_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq T] in
/-- A common bound for the phases on the product of spheres. -/
theorem exists_angle_bound : ∃ R : ℝ, 1 ≤ R ∧ ∀ m (σ : T → Spin N),
    |w.angle m (plane i j σ)| ≤ R := by
  let r (m : w.Index) : ℝ := ∑ y, |w.freq m y| + |w.phase m|
  have hr (m) : 0 ≤ r m := by positivity
  refine ⟨1 + ∑ m, r m, le_add_of_nonneg_right (Finset.sum_nonneg fun m _ => hr m),
    fun m σ => ?_⟩
  have h1 : |w.angle m (plane i j σ)| ≤ r m := by
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun y _ => ?_)) le_rfl)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_coord_le _ _ σ)
  have h2 := Finset.single_le_sum (f := r) (fun m _ => hr m) (Finset.mem_univ m)
  linarith only [h1, h2]

/-- Visible polynomials approximate a wave with its first two derivatives. -/
theorem exists_polynomial (hei : e ≠ i) (hej : e ≠ j) (hai : a ≠ i) (haj : a ≠ j) {δ : ℝ}
    (hδ : 0 < δ) : ∃ P ∈ visible T e a, ∀ σ : T → Spin N,
      |ev P σ - w.value (plane i j σ)| ≤ δ ∧
      (∀ x, |ev (MvPolynomial.pderiv x P) σ - w.jet i j x σ| ≤ δ) ∧
      ∀ x z, |ev (MvPolynomial.pderiv z (MvPolynomial.pderiv x P)) σ - w.jetJet i j x z σ| ≤ δ := by
  obtain ⟨R, hR, hang⟩ := w.exists_angle_bound (i := i) (j := j)
  let L (m : w.Index) : ℝ := 1 + ∑ x, |carry i j (w.freq m) x|
  have hL (m) : 1 ≤ L m := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hLx (m) (x) : |carry i j (w.freq m) x| ≤ L m := by
    have := Finset.single_le_sum (f := fun x => |carry i j (w.freq m) x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    linarith only [this]
  let K : ℝ := 1 + ∑ m, |w.coeff m| * L m ^ 2
  have hK : 0 < K := by positivity
  obtain ⟨q, hq⟩ := exists_cos_polynomial R hR (div_pos hδ hK)
  have hsum (c : w.Index → ℝ) (hc : ∀ m, |c m| ≤ |w.coeff m| * L m ^ 2) (g : w.Index → ℝ)
      (hg : ∀ m, |g m| ≤ δ / K) : |∑ m, c m * g m| ≤ δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun m => |w.coeff m| * L m ^ 2 * (δ / K)) fun m _ => ?_).trans ?_)
    · rw [abs_mul]
      exact mul_le_mul (hc m) (hg m) (abs_nonneg _) (by positivity)
    · rw [← Finset.sum_mul, mul_div_assoc', div_le_iff₀ hK, mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hδ.le
  refine ⟨w.replace i j q, w.replace_visible hei hej hai haj q, fun σ => ⟨?_, fun x => ?_,
    fun x z => ?_⟩⟩
  · rw [ev_replace, value, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    refine hsum w.coeff (fun m => ?_) _ fun m => (hq _ (hang m σ)).1
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (hL m))
  · rw [pderiv_replace_eq, ev_replace, jet_eq]
    change |∑ m, w.coeff m * carry i j (w.freq m) x *
      q.derivative.eval (w.angle m (plane i j σ)) - _| ≤ δ
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub, sub_neg_eq_add]
    refine hsum (fun m => w.coeff m * carry i j (w.freq m) x) (fun m => ?_) _
      fun m => (hq _ (hang m σ)).2.1
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((hLx m x).trans ?_) (abs_nonneg _)
    exact le_self_pow₀ (hL m) two_ne_zero
  · rw [pderiv_replace_eq, pderiv_replace_eq, ev_replace, jetJet_eq]
    change |∑ m, w.coeff m * carry i j (w.freq m) x * carry i j (w.freq m) z *
      q.derivative.derivative.eval (w.angle m (plane i j σ)) - _| ≤ δ
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub, sub_neg_eq_add]
    refine hsum (fun m => w.coeff m * carry i j (w.freq m) x * carry i j (w.freq m) z)
      (fun m => ?_) _ fun m => (hq _ (hang m σ)).2.2
    rw [abs_mul, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [sq]
    exact mul_le_mul (hLx m x) (hLx m z) (abs_nonneg _) (zero_le_one.trans (hL m))

end Wave

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end

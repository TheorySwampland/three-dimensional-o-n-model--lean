module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Coarse.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Report
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Channel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The support of the original vector fits even in the smallest wall
of the moving interval. The divergence is centered and polar. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Critical Filter NonGaussian Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Selection Selection.Observation.Estimate Selection.Observation.Estimate.Discrete
open Discrete.Change.Coarse (trajectory)
open Speed (spacing error)
open Equator.Peak.Wall (terminal tendsto_terminal)
open Real (exp)

variable {ν : Grid.Law} {α κ A ξ : ℝ} {k : ℕ}

/-- The report radius is negligible even after shrinking the wall by the full error factor. -/
theorem radius_window (hp : Parameters α κ) (hA : 0 ≤ A) (hξ : 0 < ξ)
    (hδ : ξ < 1/200 * (α/20) * κ) {C : ℝ} (hC : 0 < C) (K : ℕ) :
    ∀ᶠ t : ℝ in atTop,
      ((K * reportRadius (reportScale α κ) C A (terminal t) : ℕ) : ℝ) ≤ error ξ t * exp t := by
  let g := reportScale α κ
  let c := K * (2*C)
  have hc : 0 ≤ c := by unfold c; positivity
  have h := reportScale_bound hp.alpha hp.kappa
  have ht := report_negligible h (half_pos one_pos) hξ hδ 1
  filter_upwards [tendsto_terminal.eventually (h.radius_upper hC hA hp.length K),
    tendsto_terminal.eventually (absorb_depth h one_pos A 1),
    (ht.const_mul c).eventually_le_const (by simp : c * 0 < 1)]
    with t hr ha hs
  rw [Real.rpow_one,Real.rpow_one] at ha
  change c * (g (terminal t) ^ (1/2:ℝ) / error ξ t ^ (1:ℝ)) ≤ 1 at hs
  rw [Real.rpow_one,← mul_div_assoc,div_le_iff₀ (Speed.error_pos _ _),one_mul] at hs
  have hl : (terminal t : ℝ) ≤ exp t := Nat.floor_le (Real.exp_pos t).le
  refine hr.trans ?_
  change c * ((terminal t:ℝ)*g (terminal t)) * depth A (g (terminal t)) ≤ _
  rw [show c * ((terminal t:ℝ)*g (terminal t)) * depth A (g (terminal t)) =
    c * (g (terminal t) * depth A (g (terminal t))) * terminal t by ring]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left ha hc).trans hs) hl (Nat.cast_nonneg _) (Speed.error_pos _ _).le

theorem vector_local (hν : IsFreeBoundaryState betaChi ν) {U : Raw} {r : ℕ} {B : ℝ}
    (hU : Local ν U r B) (hb : ∀ i j, IsBoundedObservable (fun σ => U σ i j))
    (a : Spacing) {s : ℝ} (hs : r + 1 ≤ ⌊s⌋₊) :
    (∀ i, Reading ν s (vector a U i)) ∧ Polar (vector a U) := by
  refine ⟨fun i => ⟨bounded_vector hb a i, ((local_vector hν hU a i).enlarge hs).dependsOn,
    Ward.centered hν hU a (.inl i)⟩,?_,?_⟩
  · intro i O σ τ he
    simp only [vector,Pi.smul_apply,Grid.divergence_invariant hU i O σ τ he]
  · intro σ π b i
    simp only [vector,Pi.smul_apply,smul_eq_mul,Grid.divergence_cubic hU.cubic]
    ring

/-- Locality and polar covariance on every wall of the interval. -/
theorem trajectory_local (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ)) (D : ℝ)
    (hp : Parameters α κ) (hA : 0 ≤ A) (hξ : 0 < ξ) (hδ : ξ < 1/200 * (α/20) * κ) :
    let V := trajectory ν k hk D α κ A
    ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, error ξ t ≤ u →
      let X := vector (spacing t) (V t)
      (∀ i, Reading ν (u * exp t / 2) (X i)) ∧ Polar X := by
  let W := Grid.Window.standard k hk
  let H := Grid.heights k D
  let g := reportScale α κ
  have hC : (0:ℝ) < 102 := by norm_num
  intro V
  filter_upwards [tendsto_terminal.eventually (hp.length.eventually_ge_atTop 4),
    radius_window hp hA hξ hδ hC 6,
    tendsto_terminal.eventually (((reportScale_bound hp.alpha hp.kappa).tendsto_radius
      hC hA hp.length).eventually_ge_atTop 1)] with t hℓ hf hr u hu
  have h₀ := reportScale_pos α κ (terminal t)
  have h₁ := reportScale_le_one α κ (terminal t)
  have hM := depth_one hA h₀ h₁
  have hx := Change.sample_local hν W H hk hℓ hM (le_refl 102)
  have hy := Change.sample_translates hν W H hk hℓ hM (le_refl 102)
  let r := reportRadius g 102 A (terminal t)
  have hrad : Change.radius g (terminal t) ≤ r :=
    Change.radius_le hM h₀ h₁ (by norm_num : (1:ℝ) ≤ 102)
  refine vector_local hν (hy.smooth_local hx (Change.radius g (terminal t)))
    (fun i j => (hy.average _ i j).bounded) (spacing t) (Nat.le_floor ?_)
  have hl : 2 * (r + Change.radius g (terminal t) + 1) ≤ 6 * r := by
    change 1 ≤ r at hr
    omega
  have h₂ := (Nat.cast_le (α := ℝ) |>.mpr hl).trans
    (hf.trans (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le))
  rwa [Nat.cast_mul,Nat.cast_ofNat,mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 2)] at h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

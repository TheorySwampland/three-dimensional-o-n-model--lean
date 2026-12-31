module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Wall.Fourth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Price the radial sensor and its translation under the finite free
law. The exponential estimate is taken in that very cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report
open Equator.Trace.Source.Local.Report.External
open scoped Topology

variable {ν : Grid.Law} {α κ A D β P K : ℝ} {k n : ℕ}

open Rigid.Special.WallFilter.Score (assemble assemble_support assemble_bounded assemble_integral
  sum_price full_local)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Response.Root (Scale)
variable {μ : Grid.Law} {h : ℝ} {r : ℕ} {R : Finset Site} {F : Site → Observable}

open Chain.Marked (radial height span)
open Mesh.Chain (Label)
variable {z : Spacing → Spacing} {x : Point 2}

private theorem radial_free (hν : IsFreeBoundaryState betaChi ν)
    (hn : 0 < n) (hh : 0 < h) (hℓ : 4 ≤ span n h) (hb : height ν z n h ≤ 2)
    (hμ : Grid.Input ν r μ) (hr : ‖(n : ℝ) • x‖ + span n h / 2 < r)
    (d : Fin 2) (i : Fin 3) :
    Posterior.Controlled μ (Signal.rate radialPrice) (max 2 radialPrice)
      (h ^ 4 • signal z (mesh n) h x d) ∧
    Posterior.Controlled μ (Signal.rate radialPrice) (max 2 radialPrice)
      (h ^ 5 • moving z (mesh n) h x (0,i) d) := by
  have hc (v : Option Chain.Label) := radial.controlled_channel hν le_rfl hℓ hb
    hμ 1 ((n : ℝ) • x) v d
  constructor
  · rw [← initial hν hn hh hℓ x d hr.le]
    simp only [Chain.Variation.Plan.signal, Chain.Marked.probePlan, Chain.Variation.Plan.center,
      channel, Chain.Marked.external, ite_true, zero_add]
    exact hc none
  rw [show h^5 = h*h^4 by rw [pow_succ'],← smul_smul,← axis_eq hν hn hh hℓ x d i hr, Chain.Marked.axis, smul_smul]
  have he : h * ((n : ℝ) / span n h) = 1 / 64 := by unfold span; field_simp
  simp only [Chain.cost,Chain.Variation.Plan.ratio, Chain.Marked.probePlan,
    Chain.Variation.Plan.center, channel, Chain.Marked.external, ite_true, zero_add, he]
  have ht := hc (some (0, i))
  exact ht.of_abs_le (Signal.rate_pos _).le le_rfl le_rfl
    (ht.measurable.const_smul _) fun σ => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (by norm_num)

def sensorPrice (p : ℕ) : ℝ :=
  Posterior.momentCost (Signal.rate radialPrice) (max 2 radialPrice) p ^ ((p : ℝ)⁻¹)

theorem sensorPrice_pos (p : ℕ) : 0 < sensorPrice p :=
  Real.rpow_pos_of_pos (Posterior.momentCost_pos (Signal.rate_pos _)
    ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)) _) _

private theorem sensor_lp {X : Observable} {j : ℕ}
    (hh : 0 < h) (hx : Posterior.Controlled μ (Signal.rate radialPrice) (max 2 radialPrice)
      (h^j • X)) (p : ℕ) (hp : 0 < p) :
    MemLp X p μ.toMeasure ∧ lpNorm X p μ.toMeasure ≤ sensorPrice p * h⁻¹^j := by
  have hm := hx.measurable.aestronglyMeasurable (μ := μ.toMeasure)
  have hn : (p : ENNReal) ≠ 0 := by exact_mod_cast hp.ne'
  have ht : (p : ENNReal) ≠ ⊤ := by simp
  obtain ⟨hi,hl⟩ := hx.abs_moment (Signal.rate_pos _)
    ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)) p
  have h₁ : MemLp (h^j • X) p μ.toMeasure ∧ lpNorm (h^j • X) p μ.toMeasure ≤ sensorPrice p := by
    rw [← integrable_norm_rpow_iff hm hn ht,lpNorm_eq_integral_norm_rpow_toReal hn ht hm]
    simp only [ENNReal.toReal_natCast,Real.rpow_natCast,Real.norm_eq_abs]
    exact ⟨hi, Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hl (by positivity)⟩
  have hi' := h₁.1.const_smul (h^j)⁻¹
  rw [smul_smul,inv_mul_cancel₀ (by positivity),one_smul] at hi'
  have hl' := h₁.2
  rw [lpNorm_const_smul,show ∀ y : ℝ, (↑‖y‖₊ : ℝ) = ‖y‖ from fun _ => rfl,
    Real.norm_of_nonneg (by positivity : 0 ≤ h^j)] at hl'
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀' (by positivity)]
  exact ⟨hi',hl'⟩

theorem sensor_moment (hν : IsFreeBoundaryState betaChi ν)
    (hs : Scale n A h) (hu : 128*h ≤ 1) (hr : 16*n ≤ r) (hx : ‖x‖ ≤ 3)
    (d : Fin 2) (i : Fin 3) :
    let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
    let Y := signal z (mesh n) h x d
    let V := moving z (mesh n) h x (0,i) d
    MemLp Y 4 (freeCube r).toMeasure ∧ lpNorm Y 4 (freeCube r).toMeasure ≤ sensorPrice 4 * h⁻¹^4 ∧
      MemLp V 2 (freeCube r).toMeasure ∧ lpNorm V 2 (freeCube r).toMeasure ≤ sensorPrice 2 * h⁻¹^5 := by
  have hp := hs.positive
  have hℓ : 4 ≤ span n h := by unfold span; linarith only [hs.length]
  have hμ : Grid.Input ν r (freeCube r) := .inr ⟨r,le_rfl,rfl⟩
  have hw : ‖(n : ℝ) • x‖ + span n h / 2 < r := by
    rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),span]
    have ht : (16:ℝ)*n ≤ r := by exact_mod_cast hr
    linarith only [ht,(Nat.cast_pos.mpr hp : (0:ℝ) < n),mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n),mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)]
  obtain ⟨hy,hv⟩ := radial_free hν hp hs.spacing hℓ
    (height_le hν (Threshold.twoPoint_nonneg hν) hp hs.spacing hu) hμ hw d i
  obtain ⟨ha,hb⟩ := sensor_lp hs.spacing hy 4 (by decide)
  simpa only [Nat.cast_ofNat] using And.intro ha (And.intro hb (sensor_lp hs.spacing hv 2 (by decide)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end

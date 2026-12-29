module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.RealStandard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Concentrate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Concentrate
import Mathlib.Tactic.Linarith

/-! A single real compact spacetime source for all the translated
diamonds. Its time translation is read by the physical magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle

open MeasureTheory Critical Margin Filter QFTInfra.Foundation
open Critical.Rotation (EnergyPoint)
open Projection.Inversion (plane)
open Projection (Inside)
open Transfer (diamond)
open scoped Topology ContDiff

def test (n : ℕ) : RealTest :=
  Reading.test (concentratingWindow_smooth n) (concentratingWindow_compact n)

def energy (σ : Measure EnergyPoint) (n : ℕ) : ℝ :=
  ∫ z, z.1 * ‖concentratingTransform n z‖^2 ∂σ

theorem positive (n : ℕ) (x : Point 2) : 0 ≤ test n x :=
  concentratingWindow_nonneg n (Reading.event x)

theorem mass (n : ℕ) : (∫ x, test n x) = 1 := by
  rw [← concentratingWindow_mass n]
  exact Reading.event_preserving.integral_comp
    Reading.event.toHomeomorph.toMeasurableEquiv.measurableEmbedding (concentratingWindow n)

theorem local_test : ∀ᶠ n in atTop, ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → Inside (diamond a b) (test n) := by
  filter_upwards [concentratingWindow_shrinks (1/3) (by norm_num)] with n hn a b ha hb
  have hi := Reading.test_inside (concentratingWindow_smooth n) (concentratingWindow_compact n) hn
  refine ⟨hi.1,hi.2.trans ?_⟩
  intro x hx
  change dist (Reading.event x) 0 < 1/3 at hx
  rw [dist_zero_right,Prod.norm_def,max_lt_iff] at hx
  have hx₁ : ‖plane x‖ < 1/3 := hx.2
  have hx₂ : |x 0| < 1/3 := by rw [← Real.norm_eq_abs]; exact hx.1
  constructor <;> linarith only [hx₁,(abs_lt.mp hx₂).1,(abs_lt.mp hx₂).2,ha,hb]

variable {σ : Measure EnergyPoint} {τ : Measure ℝ} {q C : ℝ}

theorem transform (n : ℕ) : Reading.read (windowOf (test n)) = concentratingTransform n := by
  rw [test,windowOf_test]
  rfl

theorem leg_apply (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q) (n : ℕ) :
    ⇑(spectralLeg σ (test n)) =ᵐ[σ] concentratingTransform n := by
  have h := concentratingTransform_memLp hm hq hcap n
  rw [← transform] at h ⊢
  exact spectralLeg_apply h

theorem integrable (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q) (n k : ℕ) :
    Integrable (fun z => z.1^k * ‖concentratingTransform n z‖) σ := by
  have he : concentratingTransform n = smearedTransform (timeWindow n) n :=
    funext (spacetimeWindow_transform _ _)
  rw [he]
  exact smeared_integrable hm hq hcap (timeBump n).contDiff_normed
    (timeBump n).hasCompactSupport_normed n k

theorem translated {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E)
    (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q) (n : ℕ) (a : ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      J (timePhase a (spectralLeg σ (test n))) = smearedVector J g n ∧
      (∫ z, z.1 * ‖smearedTransform g n z‖^2 ∂σ) = energy σ n := by
  let g := fun s => timeWindow n (s-a)
  have hs : ContDiff ℝ ∞ g := (timeBump n).contDiff_normed.comp (contDiff_id.sub contDiff_const)
  have hc : HasCompactSupport g :=
    (timeBump n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subRight a)
  have he (z : EnergyPoint) :
      smearedTransform g n z = timePhaseSymbol a z * concentratingTransform n z := by
    rw [show concentratingTransform n z = smearedTransform (timeWindow n) n z from
      spacetimeWindow_transform _ _ z]
    unfold g
    rw [smearedTransform,smearedTransform,transform_translate,mul_assoc]
  refine ⟨g,hs,hc,?_,?_⟩
  · have hx := smearedTransform_memLp (joint_transform_memLp hm hq hcap hs hc) n
    rw [smearedVector,dite_eq_left hx]
    apply congrArg J
    apply Lp.ext
    filter_upwards [timePhase_apply a (spectralLeg σ (test n)),leg_apply hm hq hcap n,
      hx.coeFn_toLp] with z hz hl ht
    rw [hz,hl,ht,he]
  · simp only [energy,he,norm_mul,norm_timePhaseSymbol,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle
end

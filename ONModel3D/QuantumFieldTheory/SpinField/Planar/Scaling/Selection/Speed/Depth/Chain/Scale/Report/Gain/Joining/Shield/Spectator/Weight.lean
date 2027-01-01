module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual short-template multiplier is bounded on every wall. Its bound does not require a convergence rate for the magnetic unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open NonGaussian.Threshold (axial axial_pos axial_antitone boxDensity boxSum_mono)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth growth_of_contact)
open Equator.Rigid (axialUnit axialUnit_exact)
open Stress.Fixed
open Stress.Fixed.Construction.Visible.Endpoint (face face_bound face_depends face_continuous hole)
open Thermal.Dose (arm)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {b : Spacing}
    {α C L H : ℝ} {q m : ℕ}

open Stress.Fixed.Construction.ContactGrid (spinWord)
open QFTInfra.Foundation (Point)
open Speed.Depth.Radial.Magnetic.Word
variable {P D : Set Site} {F : Observable} {K : ℝ} {n : ℕ}

open Network.Eliminate (Label sampleMesh)
open Network.Eliminate.Sample (innerWord outerWord innerWord_apply sites outsideSites)
open Stress (position)
open Collision (cell)
open Stress.Insertion.Radial (Word)
variable {R : Spacing} {u v : ℝ} {a : ℕ → Spacing}

variable (hν : IsFreeBoundaryState betaChi ν) {Δ : ℝ}

open Network.Eliminate.Sample (Exterior)
open Short (gain weighted)
variable {κ : Type} [Fintype κ] {τ : Spacing}

theorem gain_le (hτ : τ.val ≤ 1) (Δ : ℝ) (b : Spacing) :
    (Short.gain hν τ Δ b).val ≤ (τ.val^Δ)⁻¹ := by
  have hp := Real.rpow_pos_of_pos τ.property Δ
  have hm : meshRadius (Identify.leg_mesh b τ) ≤ meshRadius b := by
    apply max_le_max le_rfl
    apply Nat.floor_mono
    change (τ.val⁻¹ * b.val)⁻¹ ≤ b.val⁻¹
    rw [mul_inv,inv_inv]
    exact mul_le_of_le_one_left (inv_pos.mpr b.property).le hτ
  have hu : (axialUnit hν (Identify.leg_mesh b τ)).val ≤ (axialUnit hν b).val := by
    unfold axialUnit
    dsimp only
    apply inv_anti₀
    · exact Real.sqrt_pos.mpr (half_pos (axial_pos hν _))
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (axial_antitone hν hm) two_pos.le)
  change (axialUnit hν (Identify.leg_mesh b τ)).val / ((axialUnit hν b).val * τ.val^Δ) ≤ _
  rw [div_le_iff₀ (mul_pos (axialUnit hν _).property hp),mul_left_comm,
    inv_mul_cancel₀ hp.ne',mul_one]
  exact hu

theorem weighted_price (hτ : τ.val ≤ 1) (Δ : ℝ) (b : Spacing) (c : Label u v →₀ ℝ)
    (w : Label u v) :
    |weighted (Short.gain hν τ Δ b) c w| ≤ |c w| * ((τ.val^Δ)⁻¹)^w.val.length := by
  let z := Short.gain hν τ Δ b
  change |c w * z.val^w.val.length| ≤ _
  rw [abs_mul,abs_of_pos (pow_pos z.property _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z.property.le
    (gain_le hν hτ Δ b) _) (abs_nonneg _)

theorem combination {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (J : ℕ → Set Site) (x : Label u v → ℕ → Observable)
    (h : ∀ w, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ k in atTop, Local ν (J k) (x w k) D)
    (c : Label u v →₀ ℝ) (u' : ℕ → Label u v → ℝ)
    (M : Label u v → ℝ) (hm : ∀ k w, |u' k w| ≤ M w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      Local ν (J k) (∑ w : c.support, u' k w.val • x w.val k) C := by
  choose D hD he using h
  refine ⟨∑ w : c.support, M w.val * D w.val,
    Finset.sum_nonneg (fun w _ => mul_nonneg ((abs_nonneg _).trans (hm 0 _)) (hD _)),?_⟩
  filter_upwards [eventually_all.mpr (fun w : c.support => he w.val)] with k hk
  exact Local.sum fun w => ((hk w).smul _).mono (Set.Subset.refl _)
    (mul_le_mul_of_nonneg_right (hm k _) (hD _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end

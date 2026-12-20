module

public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Proxy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.ShiftAngle

/-! The wired angular reference is the mean over constant boundary
angles, os/vector/bridge.md, lines 21–26 and 52–59. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (Record)
open Amplitude (alignedExterior inside coupling)

variable {N : ℕ+} {i j : Fin N}

private theorem angleAverage_phase (hij : i ≠ j) (β : ℝ) (D : Finset Site) (U : Record i j)
    (a : Circle) (F : C(↥D → Circle, ℝ)) :
    XY.angleAverage (XY.bondCharge D) (coupling β D (Amplitude.length U))
        (XY.bondPhase D (fun _ => XY.point.symm a)) F =
      ∫ z, F ((fun _ => a) * z) * Patch.angularDensity hij β D U z ∂XY.product (↥D) := by
  have hout (x : Site) (_ : x ∉ D) :
      Hidden.exterior hij U a x = Charge.joinSpin hij (U x, XY.point (XY.point.symm a)) := by
    rw [Homeomorph.apply_symm_apply]
    rfl
  rw [← Length.integral_circleLaw_of_exterior hij β D U _ (fun _ => XY.point.symm a) hout,
    Hidden.integral_circleLaw_exterior]
  let G : C(↥D → Circle, ℝ) := ⟨fun z => F ((fun _ => a) * z),
    F.continuous.comp (continuous_const.mul continuous_id)⟩
  refine Eq.trans ?_ (Patch.integral_angularDensity hij β D U G).symm
  rw [Patch.alignedMean_eq hij]
  have hp (z) : 0 < weight β D (fun x => (alignedExterior hij U x).val)
      (Charge.joined (↥D) hij (inside D U, z)) := Real.exp_pos _
  simp only [Amplitude.circleLaw, ProbabilityMeasure.coe_mk, integral_tilted, Real.exp_log (hp _),
    Amplitude.circleZ, smul_eq_mul, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only [G, ContinuousMap.coe_mk]
  rw [div_mul_eq_mul_div, mul_comm]

theorem integral_wiredAngles (hij : i ≠ j) (β : ℝ) (D : Finset Site) (U : Record i j)
    (F : C(↥D → Circle, ℝ)) :
    (∫ a : Circle, XY.angleAverage (XY.bondCharge D) (coupling β D (Amplitude.length U))
      (XY.bondPhase D (fun _ => XY.point.symm a)) F ∂XY.uniform) =
      ∫ z, F z * (Separation.wiredAngles hij β D).density U z ∂XY.product (↥D) := by
  refine Eq.trans ?_ (Patch.integral_wired_test hij β D U F).symm
  have hc : Continuous (fun p : Circle × (↥D → Circle) =>
      F ((fun _ => p.1) * p.2) * Patch.angularDensity hij β D U p.2) :=
    (F.continuous.comp ((continuous_pi fun _ => continuous_fst).mul continuous_snd)).mul
      ((Patch.angularDensity hij β D U).continuous.comp continuous_snd)
  simp only [angleAverage_phase hij β D U, ← integral_mul_const]
  exact integral_integral_swap (hc.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem coupling_congr (β : ℝ) {D : Finset Site} {ρ τ : Site → ℝ}
    (he : ∀ x ∈ neighborhood D, ρ x = τ x) : coupling β D ρ = coupling β D τ := by
  funext e
  obtain ⟨hs, ht⟩ := endpoints_mem e.property
  rw [coupling, coupling, he _ hs, he _ ht]

theorem wiredAngles_congr (hij : i ≠ j) (β : ℝ) {D : Finset Site} {U V : Record i j}
    (he : ∀ x ∈ neighborhood D, Amplitude.length U x = Amplitude.length V x)
    (F : C(↥D → Circle, ℝ)) :
    (∫ z, F z * (Separation.wiredAngles hij β D).density U z ∂XY.product (↥D)) =
      ∫ z, F z * (Separation.wiredAngles hij β D).density V z ∂XY.product (↥D) := by
  rw [← integral_wiredAngles, ← integral_wiredAngles, coupling_congr β he]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

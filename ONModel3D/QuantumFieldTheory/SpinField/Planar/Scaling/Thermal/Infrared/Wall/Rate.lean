module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Endpoint

/-! The same exterior-power rate passes to the component kernel. Each
fixed depth is read on the actual temperature sequence before that
depth is varied. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall

open Critical Filter MeasureTheory NonGaussian Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Fixed.Construction.Visible.Endpoint (outerWidth centers pairing)
open Stress.Insertion.Radial (Word energy)
open Infrared.Endpoint (unit unit_val)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {Δ : ℝ}

open Stress.Fixed.Construction.Visible.Endpoint (Represents)

theorem rate (hS : IsRawField S) (h : Reheat.Realization S b a z P)
    (hc : Conformal (Reheat.componentKernel P) Δ) {C : ℝ} (hC : 0 < C)
    (he : ∀ β, 0 ≤ β → β ≤ betaChi → Bound β C)
    (hi : ∀ y : Word, ∃ A > (0:ℝ), ∀ᶠ i in atTop, ∃ F,
      Represents (XY.freeState (b i)) (box (2*(width (a i)).val) : Set Site) F
        (Visible.Endpoint.inner (fun _ => unit (z i) Δ 0) (width (a i)) y) A)
    (ho : ∀ x : Word, ∃ B > (0:ℝ), ∀ n : ℕ, ∀ᶠ i in atTop,
      let q := outerWidth (width (a i)) n
      ∃ F, Represents (XY.freeState (b i)) (box (96*q.val) : Set Site)ᶜ F
        (Visible.Endpoint.outer (fun _ => unit (z i) Δ n) q x) B) :
    Volume.AtRate (Reheat.componentKernel P) Δ C := by
  intro k x y
  choose A hA hu using fun i => hi (y i)
  choose B hB hv using fun j => ho (x j)
  refine ⟨C^k * (∏ i, A i) * (∏ j, B j),
    mul_pos (mul_pos (pow_pos hC _) (Finset.prod_pos fun i _ => hA i))
      (Finset.prod_pos fun j _ => hB j),fun n => ?_⟩
  let L : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun i j => pairing (Reheat.componentKernel P) Δ n (x i) (y j)
  let M (r : ℕ) : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    ∫ σ, Visible.Endpoint.inner (fun _ => unit (z r) Δ 0) (width (a r)) (y i) σ *
      Visible.Endpoint.outer (fun _ => unit (z r) Δ n) (outerWidth (width (a r)) n) (x j) σ
      ∂(XY.freeState (b r)).toMeasure
  have hm : Tendsto M atTop (𝓝 L.transpose) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => pairing_limit hS h hc n (x j) (y i)
  have hd : Continuous (fun R : Matrix (Fin k) (Fin k) ℝ => R.det) := continuous_id.matrix_det
  have ht := ((hd.tendsto _).comp hm).abs
  rw [Matrix.det_transpose] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_all.mpr hu,eventually_all.mpr (fun j => hv j n)] with i hk hl
  have hb := (Length.in_band (b i).property).1.le
  exact determinant (XY.freeState_free hb) hC (he _ hb (b i).property.2) (width (a i)) n hk hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall
end

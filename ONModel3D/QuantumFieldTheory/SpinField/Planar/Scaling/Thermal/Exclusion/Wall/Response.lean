module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Scale

/-! Uniform integrability on the actual single wall in the free
fourfold cube follows from subsequential recovery of the physical
heat-bond direction and the bounded twist estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open Exclusion.Wall
open Exclusion.Wall.Response (own rescale)

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ}
  {ν : State} {S : LatticeFamily} {hS : IsRawField S} {f : RealTest}

theorem Recovers.response (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) (hn : Tendsto n l atTop) :
    Prediction.Response l ν n := by
  rw [Prediction.response_iff hn]
  intro ρ hρ ε hε
  obtain ⟨B,hB,hb⟩ := Prediction.ratio_bound hν hS hf (h.onClusters hν hf) (fun _ h => h.2) hρ
  obtain ⟨D,hD,hd⟩ := own h hν hf ht (div_pos hε hB)
  refine ⟨B * D,by positivity,?_⟩
  filter_upwards [hn.eventually hb,
    ((tendsto_nat_floor_mul_atTop _ hρ).comp hn).eventually hd] with i hi hi'
  exact rescale hν hi' hD hi ((mul_le_mul_of_nonneg_right hi (div_pos hε hB).le).trans_eq
    (mul_div_cancel₀ _ hB.ne'))

theorem Recovers.smallEvents (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) : Prediction.SmallEvents ν :=
  (h.response hν hf ht tendsto_id).smallEvents hν

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

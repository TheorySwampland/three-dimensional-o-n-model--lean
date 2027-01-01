module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Follow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Local

/-! Take an empty exterior magnetic test to recover the actual
letter marginals. The same readers are used on all finite sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Reflection

open Stress.Shear.Net.Window (empty)
open Letter.Packet.Field (mean integral_mean)
open Carrier.Contact (Words)

variable {I : Type} {l : Filter I} {P : I → FieldLaw 2} {A : Type}
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {U : Reader A}
    {V : I → Reader A} {q : Letters A} {z : I → Letters A}

private theorem mass_of_indicator {S : Finset Site} {n : ℕ} (hS : S ⊆ box n) (x : ↥S → A)
    (he : U.sensor.draw Q = q) :
    (∫ ω, mean U n (fun y => if Meet.Reading.project hS y = x then 1 else 0) ω *
      empty.value ω ∂Q.toMeasure) = entries q S x := by
  have h₀ (ω : Field 2) : empty.value ω = 1 := Fintype.prod_empty (ι := Fin 0) _
  simp only [h₀,mul_one,integral_mean he]
  let f (u : ↥S → A) := if u = x then (1:ℝ) else 0
  refine (sum_congr rfl fun _ _ => mul_comm ..).trans ((Trace.entries_project q hS f).trans ?_)
  simp only [f,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

theorem Tests.marginal_words (h : Tests l P V Q U) (he : U.sensor.draw Q = q)
    (hv : ∀ᶠ i in l, (V i).sensor.draw (P i) = z i) : Words l z q := by
  intro S x
  obtain ⟨n,hS⟩ := (StatisticalMechanics.eventually_subset_box S).exists
  let g (y : Word A n) := if Meet.Reading.project hS y = x then (1:ℝ) else 0
  have ht := h (f := g) tendsto_const_nhds empty
  rw [← mass_of_indicator hS x he]
  exact ht.congr' (hv.mono fun _ hi => mass_of_indicator hS x hi)

end Reflection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end

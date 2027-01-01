module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Expansion.Transport
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Flatten groups of repeated legs without changing their order
inside any one group or introducing extra factorials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

namespace Expansion

open MeasureTheory Finset Reference.Observation
open Stress.Shear.Net.Law (memLp_product memLp_power)
open scoped Classical
variable {J : Type} [Fintype J] {μ : FieldLaw 2}
  (f : J → SpinTest 2) (e : J → ℝ)

open QFTInfra.Foundation (Point)
open Critical.Interaction (Kernel)

variable {Δ : ℝ} (d : J → Input Δ) (k : J → ℕ)

abbrev Tuple (k : J → ℕ) := ∀ j, Fin (k j) → Point 2

def gather : Tuple k ≃ᵐ (Copies k → Point 2) :=
  (MeasurableEquiv.piCurry (fun (i : J) (_ : Fin (k i)) => Point 2)).symm

def flatten : Tuple k ≃ᵐ Integral.Config (count k) :=
  (gather k).trans (MeasurableEquiv.piCongrLeft (fun _ => Point 2)
    (Fintype.equivFin (Copies k)))

theorem gather_preserving : MeasurePreserving (gather k) volume volume := by
  refine ⟨(gather k).measurable,?_⟩
  symm
  refine Measure.pi_eq (μ := fun _ => volume) fun s _ => ?_
  have he : gather k ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : J => Set.univ.pi (fun j => s ⟨i,j⟩)) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi]
    exact ⟨fun h i j => h ⟨i,j⟩,fun h ⟨i,j⟩ => h i j⟩
  rw [MeasurableEquiv.map_apply,he,volume_pi_pi,Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun _ _ => volume_pi_pi _

theorem flatten_preserving : MeasurePreserving (flatten k) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => Point 2)
    (Fintype.equivFin (Copies k))).comp (gather_preserving k)

theorem flatten_apply (x : Tuple k) (i : Copies k) :
    flatten k x (Fintype.equivFin (Copies k) i) = x i.1 i.2 :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Point 2)
    (Fintype.equivFin (Copies k)) (gather k x) i

theorem flatten_product (g : J → Point 2 → ℝ) (x : Tuple k) :
    ∏ i, g (source k i) (flatten k x i) = ∏ j, ∏ l, g j (x j l) := by
  rw [← Equiv.prod_comp (Fintype.equivFin (Copies k)) (fun i => g (source k i) (flatten k x i))]
  simp only [source,Equiv.symm_apply_apply,flatten_apply,Fintype.prod_sigma]

end Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end

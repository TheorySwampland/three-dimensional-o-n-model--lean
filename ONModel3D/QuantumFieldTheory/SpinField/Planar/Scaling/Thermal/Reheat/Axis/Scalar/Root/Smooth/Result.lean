module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth.Vertical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth.Transport
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Transport

/-! The thermal tensor is continuously differentiable in its insertion
point off the magnetic diagonals. The construction uses the same rule at
every dilation of the magnetic law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root

open Critical Filter Matrix QFTInfra.Foundation
open scoped Topology

variable {S : LatticeFamily} {K : Set (FieldLaw 2)} {Q : FieldLaw 2} {D η c C : ℝ}
    {n : ℕ} {y : Config 2 n} {x : Point 2}

namespace Smooth

private theorem centered (d : Rule S K D) (hS : IsRawField S) (hf : Q ∈ family S)
    (hQ : Q ∈ K) (ht : Curl.TensorLaw (d.tensor Q hQ))
    (l : Fin n → Fin 2) (hg : Gap (Fin.cons center y)) (i j : Fin 3) :
    ContDiffAt ℝ 1 (d.tensor Q hQ n l y i j) center := by
  obtain ⟨M⟩ := Reflection.of_family hS hf
  obtain ⟨b,a,z,hw⟩ := hf
  have h := d.samples Q hQ b a z hw
  obtain ⟨p,q,e,hp,hq,hl,hy⟩ := split l hg
  refine (vertical h hw hS d.positive.le M ht hp hq i j).congr_of_eventuallyEq ?_
  filter_upwards [Curl.separated_eventually hg.injective] with u hu
  have he := reindex h hw.fine l hu e i j
  rw [hl,hy] at he
  exact he.symm

theorem of_gap (d : Rule S K D) (hS : IsRawField S) (hf : Q ∈ family S)
    (hQ : Q ∈ K) (ht : Curl.TensorLaw (d.tensor Q hQ))
    (l : Fin n → Fin 2) (hg : Gap (Fin.cons x y)) (i j : Fin 3) :
    ContDiffAt ℝ 1 (d.tensor Q hQ n l y i j) x := by
  refine of_translation (d.translates hQ hf i j) hg.injective (center-x) ?_
  rw [add_sub_cancel]
  apply centered d hS hf hQ ht
  have h : Gap ((fun z : Point 2 => z + (center-x)) ∘ Fin.cons x y) := hg.shift _
  rw [Fin.comp_cons] at h
  simpa only [Function.comp_def,add_sub_cancel] using h

end Smooth

open Smooth

/-- Regularity of the entries needed for differentiation of the trace packet. -/
theorem Rule.smooth (d : Rule S K D) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (hK : K ⊆ family S)
    (hKi : ∀ Q ∈ K, ∀ t : ℝ, action t Q ∈ K) (hd : d.Common)
    (ht : ∀ Q hQ, Curl.TensorLaw (d.tensor Q hQ))
    (Q : FieldLaw 2) (hQ : Q ∈ K) {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2)
    (hi : Function.Injective (Fin.cons x y)) (i j : Fin 3) :
    ContDiffAt ℝ 1 (d.tensor Q hQ n l y i j) x := by
  obtain ⟨O,hO,hsep⟩ := exists_direction hi
  obtain ⟨r,hr,hs⟩ := height_gap (y := O.mulVec ∘ Fin.cons x y) hsep
  have hgap : Gap ((fun z : Point 2 => r⁻¹ • z) ∘ (O.mulVec ∘ Fin.cons x y)) := hs
  rw [Fin.comp_cons,Fin.comp_cons] at hgap
  have ho : Function.Injective (Fin.cons (O *ᵥ x) (O.mulVec ∘ y)) := by
    rw [← Fin.comp_cons]
    exact fun _ _ he => hsep (congrFun he 0)
  obtain ⟨b,a,z,hw⟩ := hK hQ
  have hp := (hw.strict hS hg hη hc hC).positive r hr
  have hR := hKi Q hQ (Real.log r)
  refine of_rotation (ht Q hQ) hi hO (fun k t => ?_) i j
  exact of_dilation (d.follows hd hQ r hr hR hp k t) hr hp ho
    (of_gap d hS (hK hR) hR (ht _ hR) l hgap k t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root

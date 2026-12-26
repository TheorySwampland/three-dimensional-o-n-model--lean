module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Selected
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Strict

/-! Spend half the increment budget on a common strictly positive
cutoff. Choose the least multiplicity using the other half. The
resulting patch member keeps a margin on both original supports. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Critical Collision QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {q : Orbit.Cycle} {D : Set (Point 2)} {A : Source} {ε : ℝ}

theorem visible_center (h : Orbit.Selected ν S z μ Δ q) (ho : IsOpen D)
    (hne : D.Nonempty) (ha : SupportedIn D A) (he : 0 < ε) :
    ∃ B ∈ patch D A ε, (∀ i, ∀ x ∈ tsupport ⇑(A i), A i x < B i x) ∧
      0 < first μ B ∧ ∃ x ∈ D, Visible μ B x := by
  obtain ⟨W,hw,hn,U,_,hu,hW⟩ := reserve ho hne ha
  obtain ⟨c,hc,hs⟩ := small_smul (half_pos he) (fun _ => W)
  let C : Source := fun _ => c • W
  have hC : SupportedIn D C := hw.smul hc.le
  have hA := ha.add hC
  have hp : 0 < first μ (A + C) :=
    first_pos_of_strict h.regular hA.valid
      (strict_coefficient h.regular h.strict ha.valid (hC.valid 0) (smul_ne_zero hc.ne' hn))
  have hbase : A + C ∈ patch D (A + C) (ε/2) :=
    ⟨0, SupportedIn.zero D, size_zero.trans_lt (half_pos he), (add_zero _).symm⟩
  obtain ⟨B,hB,hpB,hmin⟩ := minimum h.regular hA ⟨_,hbase,hp⟩
  have hb := supported_of_patch hA hB
  have hvis := (simple_minimum h.regular h.unit (by linarith only [h.lower])
    (by linarith only [h.upper]) h.square_zero hb hpB hmin).2
  obtain ⟨E,hE,heE,hBE⟩ := hB
  refine ⟨B, ⟨C + E,hC.add hE,?_,hBE.trans (add_assoc _ _ _)⟩, ?_, hpB, hvis⟩
  · exact (size_add_le C E).trans_lt ((add_lt_add hs heE).trans_eq (add_halves ε))
  intro i x hx
  rw [hBE]
  change A i x < A i x + c * W x + E i x
  rw [hW x (hu i hx), mul_one]
  exact (lt_add_of_pos_right _ hc).trans_le (le_add_of_nonneg_right ((hE i).1 x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

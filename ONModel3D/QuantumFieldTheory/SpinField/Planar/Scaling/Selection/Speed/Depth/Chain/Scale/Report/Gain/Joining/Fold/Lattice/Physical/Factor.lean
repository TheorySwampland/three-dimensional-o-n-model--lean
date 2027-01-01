module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Physical.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Reading.Stencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Reading.Projection
public import UniqueCFT.Lattice.Report.Local

/-! Separate the projection from all translated stencils before averaging the spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Physical

open Finset MeasureTheory
open UniqueCFT.Report (Law Reads)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open Chain.Scale.Report.Gain.Carrier (Reported reader repeated_read)
open Chain.Scale.Report.Gain.Carrier.Balance (crop atSite atSite_inj move_inside)
open Chain.Scale.Report.Gain.Carrier.Tier (sum_inj)
open Chain.Scale.Report.Gain.Temporal (near_support remote_support)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open StatisticalMechanics (move shift)
open Word.Survey (Sheet innerSheet)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] {L n m j N : ℕ} {P : Sensor A 0 L}
    {f : Word A n → ℝ} {e : Site} {ν : ProbabilityMeasure Ω} {κ δ : ℝ}

def side (N : ℕ) := univ.filter fun i : ↥(box (4*N)) => i.val ∈ box (N/2)

omit [Fintype A] in
theorem sample_side (he : ‖e‖ ≤ 1) (hj : j+n ≤ N/2) (f : Word A n → ℝ) :
    Reads (side N) (sample N e f j ∘ innerSheet N) := by
  intro y z h
  have hd : StatisticalMechanics.move (j • e) (box n) ⊆ box (2*N) := move_inside (axis_mem he j) (by omega)
  have hb := move_inside (axis_mem he j) hj
  simp only [Function.comp_apply,sample,dite_eq_left hd]
  apply congrArg f
  funext i
  have hi : j • e + i.val ∈ box (N/2) := hb ((StatisticalMechanics.mem_move _ _).mpr i.property)
  exact h ⟨j • e + i.val,Critical.Cut.box_subset (by omega : N/2 ≤ 4*N) hi⟩
    (mem_filter.mpr ⟨mem_univ _,hi⟩)

omit [Fintype A] in
theorem stencil_side (he : ‖e‖ ≤ 1) (hj : j+m+n ≤ N/2) (f : Word A n → ℝ) :
    Reads (side N) (stencil N e f m j ∘ innerSheet N) := by
  induction m generalizing j with
  | zero => exact sample_side he (by omega) f
  | succ m ih =>
    intro y z h
    rw [stencil_succ,composed_sub,Pi.sub_apply,Pi.sub_apply,
      ih (j := j+1) (by omega) y z h, ih (j := j) (by omega) y z h]

variable [MeasurableSpace A] {q : Reference.Letters A}

private theorem prediction_side (g : Word A (2*N) → ℝ) :
    Reads (side N)ᶜ (predict q N g) := by
  intro y z h
  apply predict_const
  funext i
  exact h i.val (mem_compl.mpr fun hi => i.property (mem_filter.mp hi).2)

theorem separate (P : Sensor A 0 L) (he : ‖e‖ ≤ 1) (hj : j+m+n ≤ N/2)
    (f : Word A n → ℝ) (g : Word A (2*N) → ℝ) (σ : Ω) :
    response P (fun y => stencil N e f m j (innerSheet N y) * predict q N g y) σ =
      response P (stencil N e f m j ∘ innerSheet N) σ * response P (predict q N g) σ :=
  Law.array_disjoint (stencil_side he hj f) (prediction_side g) disjoint_compl_right
    (fun i : ↥(box (4*N)) => P.read σ i.val)

theorem outside {D : ℕ} (hd : (D:ℝ)+L < (width L:ℝ)*((N/2:ℕ):ℝ)) (g : Word A (2*N) → ℝ) :
    DependsOn (response P (predict q N g)) (box D : Set Site)ᶜ :=
  remote_support P hd _ predict_far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Physical
end

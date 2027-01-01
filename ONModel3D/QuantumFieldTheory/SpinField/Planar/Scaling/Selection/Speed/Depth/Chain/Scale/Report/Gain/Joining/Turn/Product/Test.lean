module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Tensor

/-! Restrict a tested observation on the registered product to one of its slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Acceleration
open Calibration.Symmetry
open Support (Space Fiber Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y X' Y' : Finset Site}
    {η θ : Wide} {g : Group3} {n m l : ℕ} {P : Fin n → Finset Site}
    {Q : Fin m → Finset Site} {e : Fin n ≃ Fin m}

open Function (update)
open Letter.Period.Magnetic.Initial (tuple_tested)

theorem tested_tensor {A : Fin n → Type} [∀ i, MeasurableSpace (A i)]
    (a : ∀ i, A i) (x : ∀ i, N (A i)) (i : Fin n) (T : Table.Map (∀ i, A i)) :
    Tested (fun M => N.eval _ (Support.tensor a (update x i M)) T) := by
  let U := N.pre (Support.diagonal (α := A)) Support.measurable_diagonal T
  obtain ⟨L,hL⟩ := tuple_tested (fun j => Support.fill a j (x j)) i U
  refine ⟨N.pre (update a i) (measurable_update a) L,fun M => ?_⟩
  have he : (fun j => Support.fill a j (update x i M j)) =
      update (fun j => Support.fill a j (x j)) i (Support.fill a i M) := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    simp [h]
  change N.eval _ (N.tuple (fun j => Support.fill a j (update x i M j))) U = _
  rw [he]
  exact hL (Support.fill a i M)


theorem tested_slot (L : Layout F u v r s P X) (η : Wide)
    (hA : 1 ≤ F.protect) (hu : u < 1/2)
    {T : Space F v s X →L[ℝ] ℝ} (ht : Tested T)
    (x : ∀ i, Space F u r (P i)) (i : Fin n) :
    Tested (T.comp ((L.product η hA hu).toContinuousLinearMap x i)) := by
  obtain ⟨U,hU⟩ := ht
  let V := N.pull L.assemble (fun w => L.ratio w η.val)
    L.measurable_assemble (L.measurable_ratio _) (L.cost_pos _).le
    (fun w => L.ratio_le w hA hu η.nonneg) U
  obtain ⟨W,hW⟩ := tested_tensor (fun j => Support.unit F u r (P j)) x i V
  exact ⟨W,fun M => (hU _).trans (hW M)⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end

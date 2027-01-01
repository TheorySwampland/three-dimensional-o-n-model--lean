module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Apart

/-! The actual coarsening operation reads the union of the original graph items even when empty graphs overlap their neighbors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Reference Atlas Pressure.Geometry Finset Translation.Vacuum
open Spherical.Projection.Registration
open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {n b : ℕ}
    {A : ℝ} {ha : 0 ≤ A} {u : Finset (Object (Cell (n*b)))}

variable {J : Type} [Fintype J] [Nonempty J] {t t' : J → Finset (Cell (n*b))}
    {y : Finset (Cell n)}

open Model

theorem assemble_raw (hn : 0 < n) (hb' : 4 ≤ b) (hb : 0 < b)
    (ht : ∀ j, (contact (n*b) A ha).Connected (t j)) (hA : 16 ≤ A) (hL : A ≤ 3*M.radius)
    (hs : ∀ j, t' j ⊆ t j) (hp : M.Apart Cell.center (1/((n*b:ℕ):ℝ)) t')
    (hy : ∀ j, (t j).image (Cell.parent hb) ⊆ y)
    (g : J → Graph) (hg : ∀ j, M.Valid Cell.center (1/((n*b:ℕ):ℝ)) (t' j) (g j)) :
    M.forget Cell.center (1/(n:ℝ)) y
      (gather hn hb' hb ht hA hL y (fun j => M.raw (1/((n*b:ℕ):ℝ)) (g j))) =
      M.raw (1/(n:ℝ)) (pool g) := by
  have hv := gather_valid hn hb' hb hA hL hp
    (fun j => (image_mono (Cell.parent hb) (hs j)).trans (hy j)) g hg
  have hf (j : J) := enlarged (hg j) (hs j)
  change M.forget _ _ _ (M.restrict _ _ _ (M.collect _ J (fun j => bundle hn hb' hb
    (ht j) hA hL (M.raw (1/((n*b:ℕ):ℝ)) (g j))))) = _
  simp only [bundle_raw hn hb' hb (ht _) hA hL _ (hf _),collect_raw]
  have he := M.restrict_raw Cell.center (1/(n:ℝ)) y ⟨pool g,hv⟩
  exact (congrArg (M.forget Cell.center (1/(n:ℝ)) y) he).trans
    (M.forget_atom Cell.center (1/(n:ℝ)) y ⟨pool g,hv⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end

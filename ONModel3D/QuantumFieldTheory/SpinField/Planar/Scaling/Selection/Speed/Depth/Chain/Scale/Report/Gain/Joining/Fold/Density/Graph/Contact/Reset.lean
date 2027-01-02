module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Shell

/-! A common physical center makes the unit error vanish at every shell. The truncated identity then holds for the unmodified exterior diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

open Reconcile.Dynamic (rule)
open Room (ClearAt)

variable [Fintype κ] (b : Book κ) {L : Space J →ₗ[J] J}
    (G : Sphere → Matrix κ κ J) {Y : Type} [CommRing Y] [Algebra J Y]
    (p : Space J →ₐ[J] Y)
    (hp : ∀ x y, p x = p y → L x = L y)
    {F} {O : Flow.Family} {g : Sphere} (hf : Fit F) (hc : ClearAt F O g)
    (u : Column J) (a : Color J) (c : Fin 2)

local notation "V" => reader b L G hf hc

include hp

theorem error_zero (n T : ℕ)
    (h : ∀ d, u.ratio (F.sink n g) • p (u.point (F.sink (n+1) g) d) =
      p (u.point (F.sink n g) d)) :
    error F b L G V u a g c n T = 0 := by
  refine sum_eq_zero fun d _ => ?_
  have hv := reader_project b G p hp hf hc
    (packet_project F b G p hp (F.sink n g) n ((map_smul p _ _).trans (h d)))
  rw [weighted,LinearMap.smul_apply,exterior,LinearMap.comp_apply,map_sub,map_sub,
    through_apply,through_apply,hv,sub_self,smul_zero,mul_zero]

theorem finite (T : ℕ)
    (h : ∀ n < T, ∀ d, u.ratio (F.sink n g) • p (u.point (F.sink (n+1) g) d) =
      p (u.point (F.sink n g) d)) :
    V (column F u a g c T) =
      ∑ n ∈ range T, shell F b L G V u a g c n (T-n) := by
  rw [decompose]
  exact sum_congr rfl fun n hn => by
    rw [error_zero b G p hp hf hc u a c n _ (h n (mem_range.mp hn)),add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end

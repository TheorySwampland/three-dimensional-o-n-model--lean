module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Entry

/-! Construct one actual parent contribution from the fine row, with the prescribed lift used exactly on isolated inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen

open Finset Network Network.Flow Acceleration
open Support (Space Fiber)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ}
    {X Z : Finset Site} {D V T : Finset (Finset Site)}

open Slot (Mass)
open Turn.Draw (Marked Mark choices mem_choices Choice assemble)
open Acceleration.Cluster (Scheme site castMap)
open Acceleration.Register (Packet)
variable {q H δ : ℝ} {m a : ℕ} {S : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (P : Mass F u →L[ℝ] Mass F u)

def product (h : Packet H D) (v : Mark D) (x : Row F u r) : Space F u r (Turn.Draw.output m v) :=
  Bundle.extend F r g.room _ ((Turn.Draw.placement g h v).product η g.protect g.small
    (fun i => adapt P r m H D (site h i) (x (site h i))))

theorem product_line (h : Packet H D) (v : Mark D) (x : Bundle.Activity F u r) :
    product g η P h v (line q x) =
      Turn.Draw.merge g η h v q (fun _ => Bundle.duplicate F u r P x) := by
  rw [product,Turn.Draw.merge_apply]
  simp only [adapt_line]

theorem product_local (h : Packet H D) (v : Mark D) {x y : Row F u r}
    (he : ∀ X ∈ D, x X = y X) : product g η P h v x = product g η P h v y := by
  unfold product
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  rw [he (site h i) (h.enumerate i).property]

theorem product_measured (hP : Stable P) (h : Packet H D) (v : Mark D)
    (x : Row F u r) (hX : X ∈ D)
    {f : Space F u r (Turn.Draw.output m v) → ℝ} (hf : Tested f) :
    Tested (fun M => f (product g η P h v (update x X M))) := by
  obtain ⟨i,hi⟩ := h.enumerate.surjective ⟨X,hX⟩
  have he : site h i = X := congrArg Subtype.val hi
  subst X
  let y := fun j => adapt P r m H D (site h j) (x (site h j))
  have hu (M) :
      (fun j => adapt P r m H D (site h j) (update x (site h i) M (site h j))) =
        update y i (adapt P r m H D (site h i) M) := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, Function.update_self]
    have hn : site h j ≠ site h i := fun hj' => hj (h.enumerate.injective (Subtype.ext hj'))
    rw [Function.update_of_ne hn,Function.update_of_ne hj]
  obtain ⟨L,hL⟩ := hf
  let G := (N.eval _).flip L
  have hG : Tested G := ⟨L,fun _ => rfl⟩
  have hB : Tested (G.comp (Bundle.extend F r g.room (Turn.Draw.output m v))) :=
    Turn.tested_reindex _ _ hG
  have hC := Turn.tested_slot (Turn.Draw.placement g h v) η g.protect g.small hB y i
  simp only [hL,product,hu]
  exact hP.adapt _ hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end

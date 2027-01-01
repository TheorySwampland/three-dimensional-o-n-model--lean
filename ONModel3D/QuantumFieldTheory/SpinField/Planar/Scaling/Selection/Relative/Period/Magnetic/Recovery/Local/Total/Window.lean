module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Uniform

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Total.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Pure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Background


/-! Evaluate the moving gap graph when all child slots carry vacuum. The remaining head is the same as the single insertion in the parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Total

open Network Network.Flow Finset Module
open UniqueCFT.Rigidity.Arc (Jet)
open Flow.Slot (Mass point)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout place stack)
open Report (vacuum)
open Initial.Place (blank)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {q u v s : ℝ} {n k : ℕ}
    (L : Layout F q u k) (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)


variable {a : Spacing} (h : Margin F q v u s a) (V : Values n (Mass F q))
    (L : Layout F u u k) (hs : ∀ i, s ≤ (L.scale i).val)

def head (y : cube v) : Layout F q u 1 := h.blank.layout y

theorem source (y : cube v) :
    h.source η hA hq V y = fun j => (head h y).product η hA hq (fun _ => V j) := by
  let x : Fin 0 → Mass F q := Fin.elim0
  have he : (Fin.elim0 : Fin 0 → Values n (Mass F q)) = fun i => Power.pure 1 (x i) :=
    funext fun i => Fin.elim0 i
  unfold Margin.source Window.atPoint
  rw [he,Level.front]
  refine funext fun j => congrArg ((head h y).product η hA hq) (funext fun i => ?_)
  rw [show i = 0 by omega]
  rfl

def embed (L : Layout F u u k) (y : core v L) : cube v := ⟨y.val,y.property.1⟩

theorem core_point (y : core v L) :
    (h.window L hs).window.atPoint η hA hq V (fun _ => Power.pure 1 (vacuum F q η)) y =
      h.source η hA hq V (embed L y) := by
  rw [source η hA hq h V]
  unfold Window.atPoint
  rw [Level.front]
  funext j
  have he : (Fin.cons (V j) (fun _ => vacuum F q η) : Fin (k+1) → Mass F q) =
      Function.update (fun _ => vacuum F q η) 0 (V j) := by
    rw [Local.Point.reset]
  rw [he,product_one]
  rfl

theorem core_column :
    (h.window L hs).window.column η hA hq V (fun _ => Power.pure 1 (vacuum F q η)) =
      fun j => (h.window L hs).window.insert η hA hq (Fin.cons (V j) (fun _ => vacuum F q η)) := by
  let H := (h.window L hs).window
  change multiply n (H.insert η hA hq) _ = _
  rw [← funext (H.product_apply η hA hq),Level.front]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Total
end

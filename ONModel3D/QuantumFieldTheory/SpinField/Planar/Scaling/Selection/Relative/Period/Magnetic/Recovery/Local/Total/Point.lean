module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Total.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Insert


/-! The cubic Jacobian cancels exactly inside each child of the vacuum layout. Only the enlarged head slot needs remote clearance. -/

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
    (L : Layout F u u k) (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)

variable {a : Spacing} (h : Margin F q v u s a) (i : Fin k) (hu : u < 1/2)


variable (hf : ∀ i, ‖L.center i‖ + (L.scale i).val*v ≤ v)
variable {η : Wide} {P : Probes n F q} {Q : Probes n F u} {R : Family → Jet ℂ n}
    (p : Full.Chart η P R) (g : Full.Chart η Q R) (hr : Initial.Place.Invariant F R)
    {V : Values n (Mass F q)} {O : Family} (ho : Exterior F u O)


include p g hr ho

theorem compare {W : Values n (Mass F q)} (H : Layout F q u 1)
    (hc : Full.Open H 0)
    (he : ∀ w, Mark.Book.Remote F w → pair (P w) V = pair (P w) W) :
    pair (Q O) (fun j => applyOne H η hA hq (V j)) =
      pair (Q O) (fun j => applyOne H η hA hq (W j)) := by
  let x : Fin 1 → Mass F q := fun _ => 0
  have hs (v : Values n (Mass F q)) :
      multiply n (H.product η hA hq) (fun _ => v) =
        fun j => applyOne H η hA hq (v j) := by
    have ht : (fun _ : Fin 1 => v) = Function.update (fun i => Power.pure 1 (x i)) 0 v :=
      funext fun i => by rw [Subsingleton.elim i 0,Function.update_self]
    rw [ht,Level.one_slot]
    refine funext fun j => congrArg _ (funext fun i => ?_)
    rw [Subsingleton.elim i 0,Function.update_self]
  rw [← hs,← hs]
  have hh := Full.insert_remote p g hr H hA hq 0 (U := fun _ => V) (V := fun _ => W)
    (fun j hj => (hj (Subsingleton.elim _ _)).elim) hc he
  have ht := mem_kernel.mp hh O ho
  rwa [pair_sub,sub_eq_zero] at ht

theorem moved (hc : Seed.Clearance h.blank.window)
    (hv : Link.Resolves P η hA hq V) (y : cube v) :
    pair (Q O) (fun j => applyOne (single L i) η hA hu (h.source η hA hq V y j)) =
      (L.scale i).val^3 • pair (Q O) (h.source η hA hq V (move L hf i y)) := by
  let B := shrink L i q h.positive.le
  let z := move L hf i y
  have hz : Full.Open (head h z) 0 :=
    ⟨hc.inside z,fun j hj => (hj (Subsingleton.elim _ _)).elim⟩
  let c := (L.scale i).val^3
  have he (w) (hw : Mark.Book.Remote F w) :
      pair (P w) (fun j => applyOne B η hA hq (V j)) = pair (P w) (c • V) := by
    rw [Level.pair_smul]
    exact hv B rfl w hw
  have hh := compare hA hq p g hr ho (head h z) hz he
  rw [source η hA hq h V,source η hA hq h V]
  change pair (Q O) (fun j =>
    applyOne (single L i) η hA hu (applyOne (head h y) η hA hq (V j))) = _
  simp_rw [order L η hA hq h i hu hf]
  rw [hh,← Level.pair_smul]
  refine congrArg _ (funext fun j => ?_)
  let Y : Fin 1 → Mass F q := fun _ => V j
  change (head h z).product η hA hq (fun l => c • Y l) =
    c • (head h z).product η hA hq Y
  rw [((head h z).product η hA hq).map_smul_univ (fun _ => c) Y,Fin.prod_univ_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Total
end

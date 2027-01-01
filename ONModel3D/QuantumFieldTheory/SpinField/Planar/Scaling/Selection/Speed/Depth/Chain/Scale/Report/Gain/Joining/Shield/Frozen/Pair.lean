module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Point

/-! Keep the newly frozen positions in the test without applying the isolated replacement to them. -/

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

structure Pair (V T : Finset (Finset Site)) (f : Row F u r → Row F u r → ℝ) : Prop where
  frozen : ∀ y, Test V (fun x => f x y)
  moving : ∀ x, Realized T (f x)

variable {f : Row F u r → Row F u r → ℝ}

theorem Pair.test (hP : Stable P) (hT : Packet H T) (c : Choice m H S T)
    (hV : Disjoint V (assemble c)) (hf : Pair V T f) :
    Test (V ∪ assemble c) (fun x => f x (rows g η P c x)) := by
  refine ⟨fun x y h => ?_,fun x X hX => ?_⟩
  · rw [rows_local g η P c (x := x) (y := y) (fun _ hi => h _ (mem_union_right _ hi))]
    exact (hf.frozen _).agree _ _ (fun _ hi => h _ (mem_union_left _ hi))
  rcases mem_union.mp hX with hX|hX
  · have he (M : Space F u r X) : rows g η P c (update x X M) = rows g η P c x :=
      rows_local g η P c (fun Y hY =>
        Function.update_of_ne (fun hy : Y = X => disjoint_left.mp hV hX (hy ▸ hY)) _ _)
    simp only [he]
    exact (hf.frozen _).tested _ _ hX
  have he (M : Space F u r X) (y : Row F u r) : f (update x X M) y = f x y :=
    (hf.frozen y).agree _ _ (fun Y hY =>
      Function.update_of_ne (fun hy : Y = X => disjoint_left.mp hV (hy ▸ hY) hX) _ _)
  simp only [he]
  exact (pull g η P hP hT c (hf.moving x).test).tested _ _ hX

theorem Pair.on_row (hP : Stable P) (hT : Packet H T) (c : Choice m H S T)
    (hV : Disjoint V (assemble c)) (hf : Pair V T f)
    {k : Row F u r → ℝ} (hk : Test (V ∪ assemble c) k)
    (he : ∀ w, f (points η w) (rows g η P c (points η w)) = k (points η w)) (x : Row F u r) :
    f x (rows g η P c x) = k x :=
  congrFun (Test.ext η (hf.test g η P hP hT c hV) hk he) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end

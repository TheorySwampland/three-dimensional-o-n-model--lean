module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Point.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Pure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Aperture


/-! Derive a single-slot jet reading directly from the remote observation of the stationary insertion. All remaining inputs are genuine ordinary atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {A B : ℝ} {w t : Family}

open MeasureTheory Filter
open UniqueCFT.Rigidity.Arc (Jet)
open Magnetic.Insertion (hard halveBy)
open Selection.Return.Local.Response
open Placement (place)
open Critical (Spacing)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)}

open Flow.Slot (Mass point)
open Placement (Layout)
open Initial.Place (omitAt)
open Mark.Book (Remote)

variable {η : Wide} {q u : ℝ} {k : ℕ} {D : Data n}
    {P₀ : Probes n F q} {P₁ : Probes n F u} (p : Full.Chart η P₀ P)
    (p' : Full.Chart η P₁ P) (r : Rule F P H D)
    (L : Layout F q u k) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (x : Fin k → Flow.Slot.Local F q) (i : Fin k) {O : Family}
    (ho : Exterior F u O)


def Recognizes (P₀ : Probes n F q) (D : Data n) (V : Values n (Mass F q)) : Prop :=
  ∀ O, Mark.Exterior O → Remote F O → pair (P₀ O) V = D.density O 0

include ho p p'

theorem socket_value (hr : Initial.Place.Invariant F P) (V : Values n (Mass F q)) :
    pair (P₁ O) (fun j => L.product η hA hq (Function.update (point η ∘ x) i (V j))) =
      pair (P₀ (Full.socket L x i O)) V := by
  rw [Full.pair_sum,Full.pair_sum]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (· * basis n j) (Full.socket_test p p' hr L hA hq i x ho _)

include r

theorem insert_value (hpos : 0 < q) (hp : Plain O) (hx : Simple x)
    (hi : Full.Open L i) {V : Values n (Mass F q)} (hV : Recognizes P₀ D V) :
    pair (P₁ O) (fun j => L.product η hA hq (Function.update (point η ∘ x) i (V j))) =
      (L.scale i).val^3 • D.density (Full.others L x i O) (L.center i) := by
  have hs := socket_ordinary L x i ho r.fit hpos hp hx
  have hm := Full.socket_remote L x i hA ho hi
  rw [socket_value p p' L hA hq x i ho r.low,hV _ hs hm]
  have he := r.affine _ ⟨hs.1,hs.2.1⟩ 0 hs.2.2 (L.center i) (L.scale i)
  have hz : place (L.center i) (L.scale i) (Full.socket L x i O) = Full.others L x i O := by
    change place (Full.frame L i).1 (Full.frame L i).2 _ = _
    rw [← Seed.plain_placed hs.1 (Full.frame L i)]
    exact Seed.back_again (hx.others L i hp) (Full.frame L i)
  rw [smul_zero,add_zero,hz] at he
  exact he.symm

variable {S : Set (Point 2)} {a : Spacing} (T : Window F q u k S a)
    (V : Values n (Mass F q)) (hV : Recognizes P₀ D V)

def withHead (x : Fin k → Flow.Slot.Local F q) : Fin (k+1) → Flow.Slot.Local F q :=
  Fin.cons (Initial.Place.blank F q) x

omit p p' ho r in
theorem Simple.withHead {x : Fin k → Flow.Slot.Local F q} (hx : Simple x) :
    Simple (Word.withHead x) := by
  intro i
  cases i using Fin.cases with
  | zero => exact fun j => Fin.elim0 j
  | succ i => exact hx i

include hV in
theorem front_value (hpos : 0 < q) (hp : Plain O) (hx : Simple x)
    (hc : Seed.Clearance T) (y : S) :
    pair (P₁ O) (T.atPoint η hA hq V (fun i => Power.pure 1 (point η (x i))) y) =
      (T.zoom.val*a.val)^3 • D.density
        (Full.others (T.layout y) (withHead x) 0 O) (T.zoom.val • y.val) := by
  have he := insert_value p p' r (T.layout y) hA hq (withHead x) 0 ho hpos hp
    hx.withHead ⟨hc.inside y,fun j hj => hc.apart y j hj.symm⟩ hV
  rw [T.head,T.aperture] at he
  rw [Window.atPoint,Level.front]
  refine Eq.trans ?_ he
  refine congrArg _ (funext fun j => congrArg _ ?_)
  rw [Local.Point.reset]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word
end

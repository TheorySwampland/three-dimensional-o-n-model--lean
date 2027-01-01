module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Echo.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Echo.Parent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Uniform


/-! The ordinary word and the inserted word are jointly multilinear. In a chosen child use the derivative coordinate instead of the widened value. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Echo

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {A B : ℝ} {w t : Family}

open Filter MeasureTheory
open UniqueCFT.Rigidity.Arc (Jet)
open Selection.Return.Local.Response
open Placement (Layout place stack)
open Flow.Slot (Mass point)
open Word (Data Rule Simple Recognizes)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n k : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)}
    {D : Data n} {q u v s : ℝ} {η : Wide} {a : Spacing}
    {P₀ : Probes n F q} {P₁ : Probes n F u} (p : Full.Chart η P₀ P)
    (p' : Full.Chart η P₁ P) (r : Rule F P H D)
    (L : Layout F u u k) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    {O : Family} (ho : Exterior F u O) (hp : Plain O)

variable (hqu : q ≤ u) (hq : q < 1/2)
    (T : Layout F u q k) (h : Margin F q v u s a)
    (hs : ∀ i, s ≤ (L.scale i).val)
    (V : Values n (Mass F q))

local notation "J" => Joint F q u n


def primary (η : Wide) (hqu : q ≤ u) : Joint F q u n →L[ℝ] Mass F u :=
  (widen hqu η).comp (ContinuousLinearMap.fst ℝ _ _)

def slope (j : Index n) : Joint F q u n →L[ℝ] Mass F u :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)

def child (η : Wide) (z : Fin k → J) (i : Fin k) : Values n (Mass F u) :=
  insert (η := η) L hA hu (fun j => primary η hqu (z j)) (fun j => (z j).2) i

def extra (η : Wide) (z : Fin k → J) : Values n (Mass F u) :=
  fun j => (h.window L hs).window.product η hA hq (Fin.cons (V j) (fun i => (z i).1))

def advance (η : Wide) (z : Fin k → J) : J :=
  (T.product η hA hu (fun i => primary η hqu (z i)),
   extra L hA hq h hs V η z + ∑ i, child L hA hu hqu η z i)

variable {m : Fin k → ℕ} (c : (i : Fin k) → Fin (m i) → ℝ)
    (z : (i : Fin k) → Fin (m i) → Joint F q u n)

theorem child_sum (i : Fin k) :
    child L hA hu hqu η (fun j => ∑ l, c j l • z j l) i =
      ∑ t : ∀ j, Fin (m j), (∏ j, c j (t j)) • child L hA hu hqu η (fun j => z j (t j)) i := by
  funext l
  rw [Finset.sum_apply]
  exact distribute_slot c z (primary η hqu) (slope l) (L.product η hA hu) i

theorem extra_sum :
    extra L hA hq h hs V η (fun j => ∑ l, c j l • z j l) =
      ∑ t : ∀ j, Fin (m j), (∏ j, c j (t j)) • extra L hA hq h hs V η (fun j => z j (t j)) := by
  funext l
  rw [Finset.sum_apply]
  exact distribute c z (fun _ => ContinuousLinearMap.fst ℝ _ _)
    (((h.window L hs).window.product η hA hq).curryLeft (V l))

theorem advance_sum :
    advance L hA hu hqu hq T h hs V η (fun j => ∑ l, c j l • z j l) =
      ∑ t : ∀ j, Fin (m j), (∏ j, c j (t j)) •
        advance L hA hu hqu hq T h hs V η (fun j => z j (t j)) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact distribute c z (fun _ => primary η hqu) (T.product η hA hu)
  simp only [Prod.snd_sum,advance,Prod.smul_snd,child_sum,extra_sum,smul_add,Finset.smul_sum,
    Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Finset.sum_comm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Echo
end

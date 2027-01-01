module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Echo.Atom


/-! Place one atomic response inside a larger letter or a packed pattern. This identity includes the full reference subtraction. -/

@[expose] public section
noncomputable section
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

variable (hqu : q ≤ u) (x : Fin k → Flow.Slot.Local F q)
    (Y : Fin k → Values n (Mass F u))

def raised (x : Fin k → Flow.Slot.Local F q) := includeLocal hqu ∘ x

def insert (U : Fin k → Mass F u) (Y : Fin k → Values n (Mass F u)) (i : Fin k) :
    Values n (Mass F u) :=
  fun j => L.product η hA hu (Function.update U i (Y i j))

include p' r ho hp in
theorem ball (hx : ∀ i, Atom v P P₁ D (x i) (Y i)) (i : Fin k) :
    Tendsto (D.cost P (join O (L.assemble (raised hqu x)).val) (x i).val.1 (Total.ball L v i))
      (𝓝[>] 0) (𝓝 (pair (P₁ O) (insert (η := η) L hA hu (point η ∘ raised hqu x) Y i))) := by
  let z := raised hqu x
  have hs : Simple z := fun j => (hx j).plain
  have he := Full.socket_exterior L z i hA ho
  have hn := Full.socket_nodes L z i O (z i)
  rw [Function.update_eq_self] at hn
  have hp₀ := hs.socket L i hp
  have ha := (hx i).cost _ he hp₀
  have ht := Word.socket_value p' p' L hA hu z i ho r.low (Y i)
  rw [show insert (η := η) L hA hu (point η ∘ raised hqu x) Y i =
    (fun j => L.product η hA hu (Function.update (point η ∘ z) i (Y i j))) from rfl,ht]
  refine ha.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t h
  exact transport r (he.join hA (z i)) (ho.join hA (L.assemble z)) (hp₀.join (hs i))
    (Full.frame L i) (L.period i) hn _ v h

include p' r ho hp in
theorem balls (hx : ∀ i, Atom v P P₁ D (x i) (Y i)) :
    Tendsto (fun t => ∑ i, D.cost P (join O (L.assemble (raised hqu x)).val)
      (x i).val.1 (Total.ball L v i) t) (𝓝[>] 0)
      (𝓝 (pair (P₁ O) (∑ i, insert (η := η) L hA hu (point η ∘ raised hqu x) Y i))) := by
  rw [Level.pair_sum]
  exact tendsto_finsetSum _ fun i _ => ball p' r L hA hu ho hp hqu x Y hx i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Echo
end

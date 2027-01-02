module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Partial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Boundary
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Collect the estimates required for a single finite root. Small shells need only the two projected end readings, and long chains need only a coarse bound on the remaining column. -/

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

open WordJet

variable [Fintype κ] (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (G : Sphere → Matrix κ κ Direction) (O : Space Direction →ₗ[Direction] Direction)
    (u : Column Direction) (a : Color Direction) (g : Sphere) (c : Fin 2)
    (k T : ℕ) (A ε : ℝ)

structure Costs : Prop where
  point : ∀ n < T, ∀ d, Decayed k T n A ε (husk F b L G O u g n d)
  stem : ∀ n < T, ∀ i, Decayed k T n A ε (Touch.stem F b L G O u g n i)
  shift : ∀ n ≤ T, ∀ d, testNorm k 1 (a (F.sink n g) d c) ≤ A
  pair : ∀ n ≤ T, ∀ d, ∀ j < T, testNorm k 1 (average u (F.sink n g) c d j) ≤ A
  diff : ∀ n < T, ∀ d, ∀ j < T, T ≤ 2*j →
    testNorm k 1 (average u (F.sink n g) c d j -
      average u (F.sink (n+1) g) c d (j-1)) ≤ ε
  raised : ∀ n < T, ∀ i d, let q := F.sink (n+1) g
    testNorm k 1 (a q d c * action b L G q i (u.point q d)) ≤ A
  shell : ∀ n < T, ∀ i, ∀ j < T, let q := F.sink (n+1) g
    testNorm k 1 (action b L G q i (spoke F u q c j)) ≤ A
  small : ∀ n < T, ∀ i, ∀ j < T, T ≤ 2*j → let q := F.sink (n+1) g
    testNorm k 1 (action b L G q i (spoke F u q c j)) ≤ ε

variable {F b L G O u a g c k T A ε}

theorem Costs.track (h : Costs F b L G O u a g c k T A ε)
    (hA : 0 ≤ A) (hε : 0 ≤ ε) (ht : 4 ≤ T) :
    Tracked F b L G O u a g c k T (gross T A) (late T ε) := by
  refine ⟨fun n hn d => decayed hA hε (h.point n hn d),
    fun n hn i => decayed hA hε (h.stem n hn i),?_,?_⟩
  · intro n hn d
    apply change_bound F u a (F.sink n g) c d hA hε ht (h.shift n hn.le d)
    · rw [sink_add]
      exact h.shift _ hn d
    · exact h.pair _ hn.le d
    · rw [sink_add]
      exact h.pair _ hn d
    rw [sink_add]
    exact h.diff n hn d
  exact fun n hn i => column_bound F u a _ c (action b L G _ i)
    hA hε ht (h.raised n hn i) (h.shell n hn i) (h.small n hn i)

def total (κ : Type) [Fintype κ] (T : ℕ) (A ε : ℝ) :=
  (T:ℝ)*((2+(Fintype.card κ:ℝ))*(2*gross T A*late T ε))

theorem Costs.bound (h : Costs F b L G O u a g c k T A ε)
    (hA : 0 ≤ A) (hε : 0 ≤ ε) (ht : 4 ≤ T)
    (h₀ : O (column F u a g c T) = ∑ n ∈ range T, Touch.shell F b L G O u a g c n (T-n)) :
    testNorm k 1 (boundary F b L G O u a g c T - O (column F u a g c T)) ≤
      total κ T A ε :=
  (h.track hA hε ht).price (by unfold late; positivity) h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end

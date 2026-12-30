module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Piece

/-! Track the support of the unclosed legs in every summand. A
completed factor retains the separation of its own word, independently
of all future choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry

open Network Diagram Cut
open QFTInfra.Foundation (Point radius)
open Finset
open scoped Classical

variable {s : Shape} {A B ε : ℝ} {x : Data s}
    {u v : Atom s} {w z : Multiset (Atom s)} {t : Point 2} {r : ℝ}
    {κ : Type} {P Q : Program (Atom s) (Key s κ)}
    {f g h : Atom s → Prop}

def Good (B ε : ℝ) (x : Data s) : Slot (Atom s) (Key s κ) → Prop
  | .inl w => Safe B ε x w
  | .inr (i,j,_,_) => j < s.2.2 i + 1

structure Guard (B ε : ℝ) (x : Data s) (P : Program (Atom s) (Key s κ)) (f : Atom s → Prop) : Prop where
  free : ∀ i, Safe B ε x (P.free i)
  place : ∀ i, ∀ u ∈ P.free i, f u
  done : ∀ i, ∀ t ∈ P.done i, Good B ε x t

namespace Guard

theorem factors (H : Guard B ε x P f) (i : P.I) (t : Slot (Atom s) (Key s κ))
    (ht : t ∈ P.factors i) : Good B ε x t := by
  rcases Multiset.mem_cons.mp ht with rfl | ht
  · exact H.free i
  exact H.done i t ht

theorem mono (H : Guard B ε x P f) (he : ∀ u, f u → g u) : Guard B ε x P g :=
  ⟨H.free,fun i u hu => he u (H.place i u hu),H.done⟩

theorem word (hw : Safe B ε x w) (hs : ∀ u ∈ w, f u) :
    Guard B ε x (Program.word (β := Key s κ) w) f :=
  ⟨fun _ => hw,fun _ => hs,fun _ _ h => (Multiset.notMem_zero _ h).elim⟩

theorem gate (i : Chain s) (j : ℕ) (hj : j < s.2.2 i + 1) (k l : κ) :
    Guard B ε x (Program.gate (i,j,k,l)) (fun _ => False) := by
  refine ⟨fun _ => ⟨by simp [Program.gate],by simp [Program.gate],by simp [Program.gate]⟩,
    fun _ _ h => Multiset.notMem_zero _ h,?_⟩
  intro q t ht
  obtain rfl := Multiset.mem_singleton.mp ht
  exact hj

theorem close (H : Guard B ε x P f) : Guard B ε x P.close (fun _ => False) := by
  refine ⟨fun _ => ⟨by simp [Program.close],by simp [Program.close],by simp [Program.close]⟩,
    fun _ _ h => Multiset.notMem_zero _ h,?_⟩
  exact H.factors

theorem sub (H : Guard B ε x P f) (G : Guard B ε x Q f) : Guard B ε x (P.sub Q) f := by
  constructor
  · exact Sum.rec H.free G.free
  · exact Sum.rec H.place G.place
  · exact Sum.rec H.done G.done

theorem mul (H : Guard B ε x P f) (G : Guard B ε x Q g)
    (hB : 0 < B) (he : 0 ≤ ε)
    (hd : ∀ u v, f u → g v → Apart B ε x u v)
    (hf : ∀ u, f u → h u) (hg : ∀ u, g u → h u) :
    Guard B ε x (P.mul Q) h := by
  refine ⟨fun i => (H.free i.1).add (G.free i.2) hB he fun u hu v hv =>
    hd u v (H.place i.1 u hu) (G.place i.2 v hv),?_,?_⟩
  · intro i u hu
    exact (Multiset.mem_add.mp hu).elim (fun p => hf u (H.place i.1 u p))
      (fun p => hg u (G.place i.2 u p))
  intro i t ht
  exact (Multiset.mem_add.mp ht).elim (H.done i.1 t) (G.done i.2 t)

theorem mul_empty (H : Guard B ε x P f) (G : Guard B ε x Q (fun _ => False))
    (hB : 0 < B) (he : 0 ≤ ε) : Guard B ε x (P.mul Q) f :=
  H.mul G hB he (fun _ _ _ h => h.elim) (fun _ h => h) (fun _ h => h.elim)

variable {ι : Type} [Fintype ι] {U : ι → Program (Atom s) (Key s κ)}

theorem combine (p : ι → ℝ) (H : ∀ i, Guard B ε x (U i) f) :
    Guard B ε x (Program.combine p U) f :=
  ⟨fun i => (H i.1).free i.2,fun i => (H i.1).place i.2,fun i => (H i.1).done i.2⟩

theorem join {F : ι → Atom s → Prop} (H : ∀ i, Guard B ε x (U i) (F i))
    (hB : 0 < B) (he : 0 ≤ ε)
    (hd : ∀ i j, i ≠ j → ∀ u v, F i u → F j v → Apart B ε x u v)
    (hf : ∀ i u, F i u → f u) : Guard B ε x (Program.join U) f := by
  constructor
  · intro y
    refine safe_sum univ (fun i => (U i).free (y i)) hB he
      (fun i _ => (H i).free _) ?_
    exact fun i _ j _ hij u hu v hv => hd i j hij u v ((H i).place (y i) u hu)
      ((H j).place (y j) v hv)
  · intro y u hu
    obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hu
    exact hf i u ((H i).place (y i) u hi)
  intro y t ht
  obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp ht
  exact (H i).done (y i) t hi

end Guard

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry
end

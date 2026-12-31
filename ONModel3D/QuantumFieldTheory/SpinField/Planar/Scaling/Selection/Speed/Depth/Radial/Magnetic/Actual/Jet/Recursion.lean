module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Linear

/-! Causal assembly in the polynomial degree. A source at index n
depends only on entries of index strictly less than n. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Reference Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert)
open Word.Arm (Sampling)
open scoped Classical

theorem recursive_choice {E : Type} [Zero E] (f : ℕ → (ℕ → E) → E)
    (h : ∀ n u v, (∀ i < n, u i = v i) → f n u = f n v) :
    ∃ u : ℕ → E, ∀ n, u n = f n u := by
  let a : ℕ → ℕ → E := Nat.rec (fun _ => 0)
    (fun n u i => if i = n then f n u else u i)
  have ha (i n : ℕ) (hi : i < n) : a n i = f i (a i) := by
    induction n with
    | zero => omega
    | succ n ih =>
      change (if i = n then f n (a n) else a n i) = _
      split
      · subst n; rfl
      exact ih (by omega)
  exact ⟨fun i => f i (a i),fun n => h n _ _ (fun i hi => ha i n hi)⟩

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m : ℕ} {q : ℕ → Letters A}
    {K : Channel (width m) A} {κ : ℝ} (hc : Meet.Mixing.Interior K)
    (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)

theorem source_congr {Y Y' : Field q} {F F' : Law A s} (n : ℕ)
    (hy : ∀ i < n, Y i = Y' i) (hf : ∀ i < n, F i = F' i) :
    source hc hκ hq Y F n = source hc hκ hq Y' F' n := by
  funext j
  have he (t : ℝ) : curve (point hκ hq Y F j) n t = curve (point hκ hq Y' F' j) n t := by
    apply sum_congr rfl
    intro i _
    rw [point,layers,hy i i.isLt,hf i i.isLt]
    rfl
  simp only [source,term,he]

abbrev Output (q : ℕ → Letters A) (s : ℕ) :=
  (∀ j, Hilbert (q j)) × (ℕ → Reverse.Row A s)

abbrev Solve (q : ℕ → Letters A) (s : ℕ) (X : Type) :=
  (ℕ → Update.Layers A) → (ℕ → Reverse.Row A s) → X → Output q s

def shift (v : ℕ → Update.Power.Pair A s) : ℕ → Update.Layers A
  | 0 => 0
  | i+1 => (v i).1

def raw (w : Solve q s X) (n : ℕ) (v : ℕ → Update.Power.Pair A s) (x : X) : Output q s :=
  w (shift v) (fun j => (v j).2) (if n = 0 then x else 0)

def applyAt (u : ∀ n, Sampling X (n+1)) (w : Solve q s X)
    (Y : X → Field q) (F : X → Law A s) (n : ℕ) (i : Fin (u n).n) : Output q s :=
  let x := (u n).point i
  raw w n (source hc hκ hq (Y x) (F x) n) x

def Built (u : ∀ n, Sampling X (n+1)) (w : Solve q s X)
    (Y : X → Field q) (F : X → Law A s) : Prop :=
  ∀ n x j, Y x n j = assemble (u n) (fun i => (applyAt hc hκ hq u w Y F n i).1 j) x ∧
    F x n j = assemble (u n) (fun i => (applyAt hc hκ hq u w Y F n i).2 j) x

theorem build (u : ∀ n, Sampling X (n+1)) (w : Solve q s X) :
    ∃ Y F, Built hc hκ hq u w Y F := by
  let E := X → Output q s
  let y (v : ℕ → E) (x : X) (n : ℕ) := (v n x).1
  let b (v : ℕ → E) (x : X) (n : ℕ) := (v n x).2
  let L (n : ℕ) (v : ℕ → E) := applyAt hc hκ hq u w (y v) (b v) n
  let f (n : ℕ) (v : ℕ → E) : E := fun x =>
    (fun j => assemble (u n) (fun i => (L n v i).1 j) x,
     fun j => assemble (u n) (fun i => (L n v i).2 j) x)
  have hp (n : ℕ) (v v' : ℕ → E) (h : ∀ i < n, v i = v' i) : L n v = L n v' := by
    funext i
    let x := (u n).point i
    have hy (j : ℕ) (hj : j < n) : y v x j = y v' x j := by unfold y; rw [h j hj]
    have hb (j : ℕ) (hj : j < n) : b v x j = b v' x j := by unfold b; rw [h j hj]
    exact congrArg (fun z => raw w n z x) (source_congr hc hκ hq n hy hb)
  obtain ⟨v,hv⟩ := recursive_choice f fun n v v' h => by
    unfold f
    rw [hp n v v' h]
  exact ⟨y v,b v,fun n x j =>
    ⟨congrArg (fun a : E => (a x).1 j) (hv n),congrArg (fun a : E => (a x).2 j) (hv n)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Graded

/-! Choose one infinite tower for a fixed direction. At degree zero keep the very same physical column and dual row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Actual.Update.Power (Pair Form extract)
open Actual.Jet (Field Law Graded point layers curve assemble assembled point_grade)
open Meet.Reading (positive Hilbert)
open Word.Arm (Sampling)
open scoped Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m s n d : ℕ} {κ : ℝ}
    {q : ℕ → Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    {Y V : X → Actual.Jet.Field q} {F D : X → Law A s}

open Actual.Jet (Solve Output raw recursive_choice basis assemble_map)
variable {u : ∀ n, Sampling X (n+1)} {w : Solve q s X} {ξ : X}

def atSample (u : ∀ n, Sampling X (n+1)) (w : Solve q s X)
    (Y : X → Actual.Jet.Field q) (F : X → Law A s)
    (V : X → Actual.Jet.Field q) (D : X → Law A s) (n : ℕ) (i : Fin (u n).n) :=
  let x := (u n).point i
  raw w (n+1) (source hc hκ hq (Y x) (F x) (V x) (D x) (n+1)) x

structure Built (u : ∀ n, Sampling X (n+1)) (w : Solve q s X) (ξ : X)
    (Y : X → Actual.Jet.Field q) (F : X → Law A s)
    (V : X → Actual.Jet.Field q) (D : X → Law A s) : Prop where
  initial : ∀ x, V x 0 = Y ξ 0 ∧ D x 0 = F ξ 0
  next : ∀ n x j,
    V x (n+1) j = assemble (u n) (fun i => (atSample hc hκ hq u w Y F V D n i).1 j) x ∧
    D x (n+1) j = assemble (u n) (fun i => (atSample hc hκ hq u w Y F V D n i).2 j) x

theorem build (u : ∀ n, Sampling X (n+1)) (w : Solve q s X) (ξ : X)
    (Y : X → Actual.Jet.Field q) (F : X → Law A s) :
    ∃ V D, Built hc hκ hq u w ξ Y F V D := by
  let E := X → Output q s
  let v (a : ℕ → E) (x : X) (n : ℕ) := (a n x).1
  let d₀ (a : ℕ → E) (x : X) (n : ℕ) := (a n x).2
  let L (n : ℕ) (a : ℕ → E) := atSample hc hκ hq u w Y F (v a) (d₀ a) n
  let f : ℕ → (ℕ → E) → E
    | 0,_,_ => (Y ξ 0,F ξ 0)
    | n+1,a,x =>
      (fun j => assemble (u n) (fun i => (L n a i).1 j) x,
       fun j => assemble (u n) (fun i => (L n a i).2 j) x)
  have hp (n : ℕ) (a b : ℕ → E) (h : ∀ i < n+1, a i = b i) : L n a = L n b := by
    funext i
    let x := (u n).point i
    have hv (j : ℕ) (hj : j < n+1) : v a x j = v b x j := by unfold v; rw [h j hj]
    have hd (j : ℕ) (hj : j < n+1) : d₀ a x j = d₀ b x j := by unfold d₀; rw [h j hj]
    exact congrArg (fun z => raw w (n+1) z x) (source_congr hc hκ hq (Y x) (F x) _ hv hd)
  obtain ⟨a,ha⟩ := recursive_choice f fun n a b h => by
    cases n with
    | zero => rfl
    | succ n =>
      funext x
      change ((fun j => assemble (u n) (fun i => (L n a i).1 j) x),
        (fun j => assemble (u n) (fun i => (L n a i).2 j) x)) = _
      rw [hp n a b h]
  refine ⟨v a,d₀ a,fun x => ?_,fun n x j => ?_⟩
  · exact ⟨congrArg (fun b : E => (b x).1) (ha 0),congrArg (fun b : E => (b x).2) (ha 0)⟩
  exact ⟨congrArg (fun b : E => (b x).1 j) (ha (n+1)),
    congrArg (fun b : E => (b x).2 j) (ha (n+1))⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end

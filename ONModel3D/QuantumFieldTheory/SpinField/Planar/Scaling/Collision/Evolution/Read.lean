module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Insert.Operation

/-! Sample the two endpoint charges independently. Inserting a vertical
edge then draws a single common site for its two opposing legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Cloud (Term sample power insertAt legs)
open Collision.Ring (Stack Zone)
open Replica.Free (Dose Legs)

def draw (x : Dose) (i j : ℕ) (f : Legs → ℝ) : ℝ :=
  sample (List.replicate i x) fun p => sample (List.replicate j x) fun q =>
    f (legs true p ++ legs false q)

theorem sum_power (x : Dose) (i j : ℕ) (F : Term → ℝ) :
    Cloud.sum (power x i j) F = draw x i j (fun u => F (u,[])) := by
  rw [power, Cloud.sum_tensor]
  rfl

theorem test_power (ν : State) (z : UnitFn) (S : Stack) (n : ℕ) (P N : Legs)
    (x : Dose) (i j : ℕ) :
    test ν z S n P N (power x i j) = draw x i j (fun u => S.read ν z n (u ++ P) N) :=
  sum_power x i j (fun u => S.read ν z n (u.1 ++ P) (u.2 ++ N))

theorem test_raise (ν : State) (z : UnitFn) (S : Stack) (n : ℕ) (P N : Legs)
    (x : Dose) (i j : ℕ) (D : Zone) :
    test ν z S n P N (Cloud.raise (Lower.window D n) (power x i j)) =
      draw x i j (fun u => D.sum n (S.mark ν z n (u ++ P) N)) := by
  let F (u : Term) := S.read ν z n (u.1 ++ P) (u.2 ++ N)
  rw [Vertical.raise_sum]
  change Cloud.sum (Lower.window D n) (fun l => Cloud.sum (insertAt l true (power x i j)) F +
    Cloud.sum (insertAt l false (power x i j)) F) = _
  simp only [Cloud.sum_insertAt, ← Cloud.sum_add_fun]
  rw [Cloud.sum_comm _ _ (fun l u => F (Cloud.insert l true u) + F (Cloud.insert l false u)),
    sum_power]
  refine congrArg (draw x i j) (funext fun u => ?_)
  rw [Lower.sum_window]
  refine congrArg (D.sum n) (funext fun l => ?_)
  rw [Stack.mark, Ring.marked, Fintype.sum_bool]
  rfl

private theorem leg_support {p : List Site} {x : Dose} {i : ℕ}
    (hp : Cloud.Picks (List.replicate i x) p) (b : Bool) :
    ∀ l ∈ legs b p, l.2 ∈ x.support := by
  intro l hl
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hl
  obtain ⟨v,hv,hm⟩ := hp.mem hy
  rwa [List.eq_of_mem_replicate hv] at hm

theorem draw_error {x : Dose} {i j : ℕ} {f g k : Legs → ℝ} {t ε : ℝ}
    (hx : Cloud.Prob x) (h : ∀ u : Legs, u.length = i+j → (∀ l ∈ u, l.2 ∈ x.support) →
      |f u - (g u + t * k u)| ≤ ε) :
    |draw x i j f - (draw x i j g + t * draw x i j k)| ≤ ε := by
  have hp (m : ℕ) : Cloud.Probability (List.replicate m x) := by
    intro w hw
    rwa [List.eq_of_mem_replicate hw]
  have he : draw x i j f - (draw x i j g + t * draw x i j k) =
      draw x i j (fun u => f u - (g u + t * k u)) := by
    simp only [draw, Cloud.sample_sub, Cloud.sample_add, Cloud.sample_const_mul]
  rw [he]
  refine Cloud.abs_sample_le_of_forall (hp i) fun p h₁ =>
    Cloud.abs_sample_le_of_forall (hp j) fun q h₂ => ?_
  refine h _ ?_ (List.forall_mem_append.mpr ⟨leg_support h₁ true, leg_support h₂ false⟩)
  simp only [legs, List.length_append, List.length_map, h₁.length_eq, h₂.length_eq,
    List.length_replicate]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
end

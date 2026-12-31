module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Static
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Growth

/-! At any fixed order a trajectory of the neutral coordinates is
polynomial in integer time. The argument uses forward differences on both tails. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis

open Critical Filter Module Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (unitTest average)
open LocalTest (regular)
open Letter.Packet.Field (Model)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)


open Letter.Packet.Field.Low (Setup)
open Letter
open MvPowerSeries
variable {v} {r : ℕ} (s : Setup v r)
    {a : Fin r → MvPowerSeries Unit ℝ} {T : Kernel v}


variable {z : ℤ → Fin r → MvPowerSeries Unit ℝ}

def Tracks (s : Setup v r) (z : ℤ → Fin r → MvPowerSeries Unit ℝ) (n : ℕ) : Prop :=
  ∀ j i, LocalTest.Prefix n (z (j+1) i) (evolve s (z j) i)

variable {s} {n : ℕ}

theorem tracked {a b : Fin r → MvPowerSeries Unit ℝ}
    (h : ∀ i, LocalTest.Prefix n (a i) (b i)) {E : Type} [AddCommGroup E] [Module ℝ E]
    (x : Series (Fin r) E) (d : Unit →₀ ℕ) (hd : d.degree ≤ n) :
    term d (pull a x) = term d (pull b x) := by
  have hp (i : Fin r) (m : ℕ) : LocalTest.Prefix n (a i ^ m) (b i ^ m) := by
    induction m with
    | zero => rw [pow_zero,pow_zero]; exact fun _ _ => rfl
    | succ m ih => rw [pow_succ,pow_succ]; exact ih.mul (h i)
  have hv (c : Fin r →₀ ℕ) (u : Finset (Fin r)) :
      LocalTest.Prefix n (∏ i ∈ u, a i ^ c i) (∏ i ∈ u, b i ^ c i) := by
    induction u using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact fun _ _ => rfl
    | @insert i u hi ih => rw [Finset.prod_insert hi,Finset.prod_insert hi]; exact (hp i _).mul ih
  rw [term_pull,term_pull]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact congrArg (· • term c x) (hv c c.support d hd)

theorem Tracks.finite (h : Tracks s z n) (hz : ∀ j i, constantCoeff (z j i) = 0)
    {E : Type} [AddCommGroup E] [Module ℝ E] (x : Series (Fin r) E)
    (d : Unit →₀ ℕ) (hd : d.degree ≤ n) :
    Axis.diff^[n+1] (fun j => term d (pull (z j) x)) = 0 := by
  have hm (k l : ℕ) (hl : n < l+k) (x : Series (Fin r) E)
      (hx : Center.Same l x 0) :
      Axis.diff^[k] (fun j => term d (pull (z j) x)) = 0 := by
    induction k generalizing l x with
    | zero =>
      funext j
      exact (pull_same (z j) hx d (by omega)).trans (by rw [map_zero,map_zero]; rfl)
    | succ k ih =>
      let y := change (Letter.step s.dynamics.F) x - x
      have hy : Center.Same (l+1) y 0 := by
        have he := Center.change_test s.dynamics.graph.zero s.dynamics.graph.flat hx
        rwa [map_zero,sub_zero] at he
      have he : Axis.diff (fun j => term d (pull (z j) x)) =
          (fun j => term d (pull (z j) y)) := by
        funext j
        unfold y
        rw [Axis.diff,map_sub,map_sub,pull_change (hz j) (Letter.step_zero s.dynamics.graph.zero)]
        exact congrArg (· - _) (tracked (h j) x d hd)
      rw [Function.iterate_succ_apply,he]
      exact ih (l+1) (by omega) y hy
  exact hm (n+1) 0 (by omega) x (fun _ hd => (Nat.not_lt_zero _ hd).elim)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A first order posterior correction and the drift of a revealed
likelihood increment have uniform quadratic errors. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Meet.Prefix (collect values attained)
open scoped Classical

variable {X I J : Type} [Fintype X] {p q : Law X} {u : X → I} {v : X → J}
    {f g : X → ℝ} {k : ℕ} {M : ℝ}


open Meet.Taylor (logChange)

variable {B d : ℝ}

variable {Y : Type} {y : X → Y}

theorem Close.linear (h : Close p q k B d) (hk : 0 < k) (u : X → I)
    (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) :
    Moment p k (M * charge B d) (fun x =>
      expect p u f x - expect q u f x - expect p u (fun z => f z * innovation p q u z) x) := by
  have he := (h.entropy hk u).mul (g := fun _ => M) hM fun _ => le_of_eq (abs_of_nonneg hM)
  exact he.dom fun x => (innovation_error p q u hf x).trans (le_abs_self _)

theorem Close.drift (h : Close p q k B d) (hk : 0 < k) (hu : Sees u y) :
    Moment p k (charge B d) (expect p y (innovation p q u)) := by
  rw [← tower p hu (innovation p q u)]
  exact (h.entropy hk u).post hk y

theorem Close.increment (h : Close p q k B d) (hk : 0 < k) (hu : Sees u y) (hv : Sees v y) :
    Moment p k (4 * charge B d) (expect p y (fun z => score p q u z - score p q v z)) := by
  have he := (h.drift hk hv).sub (h.drift hk hu) hk
  refine (he.mono (N := 4 * charge B d) (le_of_eq (by ring))).dom fun x => le_of_eq ?_
  rw [← expect_sub]
  refine congrArg abs (expect_congr p y x fun z _ => ?_)
  unfold innovation
  ring

theorem Close.increment_rev (h : Close p q k B d) (hk : 0 < k) (hu : Sees u y) (hv : Sees v y) :
    Moment q k (4 * charge B d) (expect q y (fun z => score p q u z - score p q v z)) := by
  refine (h.swap.increment hk hv hu).dom fun x => le_of_eq ?_
  refine congrArg abs (expect_congr q y x fun z _ => ?_)
  rw [score_swap p q,score_swap p q]
  ring

theorem expect_sum (p : Law X) (u : X → I) (s : Finset J) (F : J → X → ℝ) (x : X) :
    expect p u (fun z => ∑ j ∈ s, F j z) x = ∑ j ∈ s, expect p u (F j) x :=
  (slice p u x).mean_sum s fun j z => F j z.val

theorem Close.increments (h : Close p q k B d) (hk : 0 < k) (s : Finset J)
    (F : J → X → ℝ)
    (he : ∀ j ∈ s, ∃ (I I' : Type) (a : X → I) (b : X → I'), Sees a y ∧ Sees b y ∧
      ∀ z, F j z = score p q a z - score p q b z) :
    Moment p k (s.card * (4 * charge B d)) (expect p y (fun z => ∑ j ∈ s, F j z)) := by
  rw [funext (expect_sum p y s F)]
  refine Moment.sum s (F := fun j => expect p y (F j)) hk
    (mul_nonneg (by norm_num) (charge_nonneg ..)) fun j hj => ?_
  obtain ⟨I,I',a,b,ha,hb,hf⟩ := he j hj
  rw [funext hf]
  exact h.increment hk ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end

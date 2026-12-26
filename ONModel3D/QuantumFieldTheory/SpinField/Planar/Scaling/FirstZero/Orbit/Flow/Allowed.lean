module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Room
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Cauchy.Pair

/-! One bound on the reflected exterior applies to all fresh words
of bounded length. A vanishing charge therefore removes the whole
corresponding family of readings along the selected tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow

open Collision Filter
open Return (Tail)
open Collision.Evolution (Budget Band Fits Room Fresh test read barrier_axis)
open Cloud (Stage mesh_limit)
open Collision.Ring (Stack exteriorCost)
open Replica.Free (Legs)

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack} {c : ℝ}

theorem allowed (U : Tail) (hs : Fits Q A S) (hc : Room A S c) (e : Bool) (d : ℕ) :
    ∃ K : ℝ, ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
      Fresh A e c a.2 P N → P.length + N.length ≤ d →
      Vertical.Allowed ν z e c K a (test ν z S a.2 P N) := by
  have ht := Cloud.cauchy hs.strong Q.regular Q.grid Q.capacity (hc.shelters hs e) hc.pos
  rw [barrier_axis] at ht
  refine ⟨∑ i ∈ Finset.range (d+1), |exteriorCost Q.T Δ c i|, ?_⟩
  filter_upwards [(mesh_limit.mono_left (cluster_le U)).eventually ht] with a ha P N hf hd V hv
  refine (ha (hf.clear hc hs) Finset.univ hv).trans (mul_le_mul_of_nonneg_left ?_
    (Cloud.inner_nonneg Q.regular.free z a.2 hv))
  exact (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (exteriorCost Q.T Δ c i))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)))

theorem capped {X : LatticeFamily} {μ : FieldLaw 2} {U : Tail}
    (hs : Fits Q A S) (h : Sample ν X z μ Δ U)
    (hc : Room A S c) (e : Bool) (d i j : ℕ) (hz : unitReading μ i = 0 ∨ unitReading μ j = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs}, Fresh A e c a.2 P N →
      P.length + N.length ≤ d → |read ν z S e a P N i j| ≤ ε := by
  obtain ⟨K,hK⟩ := allowed U hs hc e d
  filter_upwards [hK, Lift.cap h hc.pos e i j hz K hε] with a ha he P N hf hd
  exact he _ (ha hf hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow

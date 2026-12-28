module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Cauchy.Pair

/-! A single price for the exterior signed functional survives
all bounded allocations on a common stage filter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow

open Collision Filter
open FirstZero.Return (Tail)
open FirstZero.Orbit (Cycle stage cluster_le stage_le unitReading)
open Collision.Evolution (Room Fresh test read barrier_axis)
open Cloud (Stage Vector held inner inner_eq)
open Collision.Ring (Stack exteriorCostAt)
open Replica.Free (Legs)

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ}
    {A : Evolution.Band} {S : Stack} {c : ℝ}

section

variable {K : Type} [Fintype K] [LinearOrder K] {C M T η δ : ℝ}
    {r : K → ℝ} {D : K → Ring.Zone} {t : K → ℝ} {w : Ring.Wall}

theorem cauchy_at (hp : Ring.PairedAt Γ C M T η r D t) (h : Control ν z Γ)
    (hc : Return.Odd.CapacityAt ν z Γ C M)
    (hw : w.shelters r D) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : Legs}, w.Clear n r D δ P N → ∀ s : Finset K,
      ∀ {V : Vector}, held (Ring.side w.axis (w.height n) (!w.above)) V →
        (Cloud.test (ν n) z n (Ring.fields D z n t) s P N V) ^ 2 ≤
          inner (ν n) z n w.axis (w.height n) V V * Ring.exteriorCostAt T Γ δ (P.length + N.length) := by
  filter_upwards [Return.Odd.cauchy hp h hc hw hδ] with n hn P N hP s V hV
  rw [inner_eq]
  exact hn hP s V.support V Prod.fst Prod.snd hV

end

theorem allowed_at (U : Tail) (hn : (U.val : Filter ℕ) ≤ Γ.net)
    (hs : FitsAt Q A S) (hc : Room A S c) (e : Bool) (d : ℕ) :
    ∃ K : ℝ, ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
      Fresh A e c a.2 P N → P.length + N.length ≤ d →
      Vertical.Allowed (ν a.2) z e c K a (test (ν a.2) z S a.2 P N) := by
  have ht := cauchy_at hs.strong Q.control Q.capacity (hs.shelters_at hc e) hc.pos
  have hnet : Tendsto Prod.snd (stage U : Filter Stage) Γ.net :=
    ((tendsto_snd.mono_left curry_le_prod).mono_left (stage_le U)).mono_right hn
  rw [barrier_axis] at ht
  refine ⟨∑ i ∈ Finset.range (d+1), |exteriorCostAt Q.T Γ c i|, ?_⟩
  filter_upwards [hnet.eventually ht] with a ha P N hf hd V hv
  refine (ha (hs.clear_at hf hc) Finset.univ hv).trans (mul_le_mul_of_nonneg_left ?_
    (Active.inner_nonneg (Q.control.free a.2) z a.2 hv))
  exact (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (exteriorCostAt Q.T Γ c i))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)))

theorem capped_at {X : LatticeFamily} {μ : FieldLaw 2} {U : Tail}
    (hs : FitsAt Q A S) (h : SampleAt ν X z μ Γ U)
    (hc : Room A S c) (e : Bool) (d i j : ℕ) (hz : unitReading μ i = 0 ∨ unitReading μ j = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs}, Fresh A e c a.2 P N →
      P.length + N.length ≤ d → |read (ν a.2) z S e a P N i j| ≤ ε := by
  obtain ⟨K,hK⟩ := allowed_at U h.along hs hc e d
  filter_upwards [hK, Lift.cap_on h.toSnapshot hc.pos e i j hz K hε] with a ha he P N hf hd
  exact he _ (ha hf hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Clip.Three

/-! Include all admissible words in the stage filter before summing
the allocation errors. The surviving three terms have the original
binomial weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed

open Collision Filter
open Return (Tail)
open Cloud (Stage)
open Collision.Ring (Stack)
open Collision.Evolution (Budget BudgetAt Band Fits FitsAt)
open Replica.Free (Legs)
open Projection (Proper block left right block_eq clip_sum)
open scoped Topology

section

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ} {A : Band} {S : Stack}
    {X₀ : LatticeFamily} {μ : FieldLaw 2} {U : Tail} {k : ℕ} {s : ℝ}

theorem clip_at (hf : FitsAt Q A S) (h : SampleAt ν X₀ z μ Γ U)
    (hd : Terminal.Degree (unitReading μ) (k+2)) (hs : Proper k s) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
      Coupled.Clear A a.2 P N → P.length + N.length ≤ d →
      |block ν z S k a P N - Projection.coefficient k * Coupled.pair ν z S k left (right s) a P N| ≤ ε := by
  let words (a : Stage) := {p : Legs × Legs |
    Coupled.Clear A a.2 p.1 p.2 ∧ p.1.length + p.2.length ≤ d}
  let L := (stage U : Filter Stage).bind fun a => Filter.map (Prod.mk a) (principal (words a))
  let F (q : Stage × Legs × Legs) := Coupled.raw ν z S q.1 q.2.1 q.2.2
  have ht (i j l m : ℕ) (hz : k+2 < l ∨ k+2 < m) :
      Tendsto (fun q => F q i j l m) L (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => eventually_bind.mpr ?_
    filter_upwards [raw_cap_at hf h hd d i j l m hz (half_pos hδ)] with a ha
    refine eventually_map.mpr (eventually_principal.mpr fun p hp => ?_)
    rw [Real.dist_eq,sub_zero]
    exact (ha hp.1 hp.2).trans_lt (half_lt_self hδ)
  have hc := Metric.tendsto_nhds.mp (clip_sum hs.ratio ht) ε hε
  filter_upwards [eventually_bind.mp hc] with a ha P N hp hn
  have he := eventually_principal.mp (eventually_map.mp ha) (P,N) ⟨hp,hn⟩
  rw [Real.dist_eq,sub_zero] at he
  rw [block_eq]
  exact he.le

end

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}
    {X₀ : LatticeFamily} {μ : FieldLaw 2} {U : Tail} {k : ℕ} {s : ℝ}

theorem clip (hf : Fits Q A S) (h : Sample ν X₀ z μ Δ U)
    (hd : Terminal.Degree (unitReading μ) (k+2)) (hs : Proper k s) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
      Coupled.Clear A a.2 P N → P.length + N.length ≤ d →
      |block ν z S k a P N - Projection.coefficient k * Coupled.pair ν z S k left (right s) a P N| ≤ ε :=
  clip_at hf.general h.general hd hs d hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed

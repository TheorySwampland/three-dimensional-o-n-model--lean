module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Clip.Three

/-! Include all admissible words in the stage filter before summing
the allocation errors. The three surviving terms keep their binomial
weights at each mesh before taking the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed

open Collision Filter
open FirstZero.Orbit (stage unitReading)
open FirstZero.Return (Tail)
open Cloud (Stage)
open Collision.Ring (Stack)
open Replica.Free (Legs)
open Projection (Proper block left right block_eq clip_sum)
open scoped Topology

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ} {A : Evolution.Band} {S : Stack}
    {X₀ : LatticeFamily} {μ : FieldLaw 2} {U : Tail} {k : ℕ} {s : ℝ}

theorem clip_at (hf : FitsAt Q A S) (h : SampleAt ν X₀ z μ Γ U)
    (hd : Terminal.Degree (unitReading μ) (k+2)) (hs : Proper k s) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
      Coupled.Clear A a.2 P N → P.length + N.length ≤ d →
      |block (ν a.2) z S k a P N - Projection.coefficient k * Coupled.pair (ν a.2) z S k left (right s) a P N| ≤ ε := by
  let words (a : Stage) := {p : Legs × Legs |
    Coupled.Clear A a.2 p.1 p.2 ∧ p.1.length + p.2.length ≤ d}
  let L := (stage U : Filter Stage).bind fun a => Filter.map (Prod.mk a) (principal (words a))
  let F (q : Stage × Legs × Legs) := Coupled.raw (ν q.1.2) z S q.1 q.2.1 q.2.2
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed

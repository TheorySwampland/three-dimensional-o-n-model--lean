module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Combo
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Gap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Press

/-! With the endpoint shapes fixed, pressing the two windows recovers
the product of the three single-ratio limits. The comparison error
vanishes while each window is still held fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle

open Scaling Scaling.Collision Filter
open Estimate (Pair)
open Weak (Safe End first)
open Window (Patch)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α H M : ℝ}
    {ι : Type} {l : Filter ι} {p s t q : ι → ℝ} {A B C : End} {P X Y Q : Pair} {G : Table H}

theorem limit (h : Quad.Data ν S z μ Δ α) (hg : Family ν z μ Δ α H M P Q G)
    (hr : Ratios l p s t q A B C) (hP : Safe P) (hX : Safe X) (hY : Safe Y) (hQ : Safe Q)
    [l.NeBot] {K : Patch H → Patch H → ℝ}
    (ht : ∀ u v : Patch H, Tendsto (fun i => G (p i) (q i) (s i,u) (t i,v)) l (𝓝 (K u v))) :
    Tendsto (fun w : Patch H × Patch H => K w.1 w.2) (press H X ×ˢ press H Y)
      (𝓝 (triple (first ν z α) A B C P X Y Q)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let a := triple (first ν z α) A B C P X Y Q
  have hc := press_close H (g := fun i w => Ordered.combo ν z α
      (p i) (s i) (t i) (q i) P w.1 w.2 Q)
    (combo_limit h hr hP hX hY hQ) (half_pos hε)
  have he := (hr.loss Δ H M ((half_pos zero_lt_one).trans h.lower)).const_add (ε/2)
  rw [add_zero] at he
  filter_upwards [hc] with w hw
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (le_of_tendsto_of_tendsto ((ht w.1 w.2).sub_const a).abs he ?_)
    (half_lt_self hε)
  filter_upwards [hr.pos, hr.valid H, hw] with i hi hv hwi
  exact hg.compare (p i) (q i) hi.1 hi.2.2.2 (s i,w.1) (t i,w.2)
    hv.1 hv.2.1 hv.2.2 a (ε/2) hwi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle

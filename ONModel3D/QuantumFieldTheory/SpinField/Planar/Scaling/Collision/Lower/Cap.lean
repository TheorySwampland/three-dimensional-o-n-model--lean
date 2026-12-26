module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Edge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Cap.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Separate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Thin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Thin.Region

/-! Fix the finite set of radii before choosing the separating plane.
The gap may shrink with the least radius, since the inner limit is
already zero for each such set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter
open Cloud (Stage cluster)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {b : ℕ → ℝ}

theorem mix_cap (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hc : CollisionLaw μ Δ b) {c : ℝ} (hp : 0 < c) (p n : List Bool)
    (hz : b (p.count true) = 0) :
    Tendsto (fun t => (direct ν z c t.2 (mix Δ t.1 t.2) p n).re) spread (𝓝 0) := by
  have hr : ∀ᶠ r in (radial : Filter ℝ), 0 < r ∧ r < c/8 :=
    radial_pos.and (radial_zero.eventually_lt_const (by positivity : 0 < c/8))
  have hm := (mix_thin h.lower h.upper).small.eventually_le_const zero_lt_one
  refine Tendsto.curry (f := fun B a => (direct ν z c a (mix Δ B a) p n).re) ?_
  filter_upwards [tendsto_card.eventually (eventually_gt_atTop 0), fan_all hr,
    eventually_curry_iff.mp hm, eventually_curry_iff.mp (mix_region Δ)] with B hB he hm' ha
  have hn : B.Nonempty := Finset.card_pos.mp hB
  let δ := B.min' hn / 16
  obtain ⟨hpos,hsmall⟩ := he _ (B.min'_mem hn)
  have hδ : 0 < δ := div_pos hpos (by norm_num)
  have hle : δ ≤ c/16 := by unfold δ; linarith only [hp, hsmall]
  have hd : ∀ r ∈ B, 16*δ ≤ r ∧ r < c/8 := by
    intro r hmem
    refine ⟨?_, (he r hmem).2⟩
    unfold δ
    linarith only [B.min'_le r hmem]
  have hs := Cap.separated p n hδ hle hd hm' ha
  exact (cap_of_separated h hg hc hz hδ hδ hs).congr fun a =>
    congrArg Complex.re (Cap.direct_eq ν z c Δ B p n a).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

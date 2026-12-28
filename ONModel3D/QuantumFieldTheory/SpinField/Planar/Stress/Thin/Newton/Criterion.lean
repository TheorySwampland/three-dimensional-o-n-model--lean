module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Newton.Diagonal

/-!
# Uniform axial decay from pin-field limits

A failed uniform bound supplies an axial observation of order one.
The first limit then has a positive short-distance endpoint. Rescaling
at that endpoint and taking a second limit contradicts the separated
pressure comparison.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open Critical OrderedPhase MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

namespace Newton

open NonGaussian StatisticalMechanics
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem failure (hb : ¬ SmallAxis ν) :
    ∃ (a : ℝ) (s q : ℕ → ℕ), 0 < a ∧ (∀ n, 1 ≤ s n) ∧ Tendsto q atTop atTop ∧
      ∀ n, a ≤ scaled ν (s n) (q n) 1 := by
  unfold SmallAxis at hb
  push Not at hb
  obtain ⟨a, ha, hu⟩ := hb
  choose s q hs hq hl using fun n : ℕ => hu (n + 4) (by omega)
  refine ⟨a, s, q, ha, hs, tendsto_atTop_mono
    (fun n => (Nat.le_add_right n 4).trans (hq n)) tendsto_id, fun n => ?_⟩
  rw [scaled_one]
  have hp : 0 < (q n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (hq n))
  exact ((div_lt_iff₀' hp).mp (hl n)).le

theorem smallAxis_of_limits (hν : IsFreeBoundaryState betaChi ν)
    (extract : ∀ (s q : ℕ → ℕ), (∀ n, 1 ≤ s n) → Tendsto q atTop atTop →
      ∃ (φ : ℕ → ℕ) (P : FieldLaw 1), StrictMono φ ∧ Law.Limit ν (s ∘ φ) (q ∘ φ) P)
    (data : ∀ (s q : ℕ → ℕ) (P : FieldLaw 1), (∀ n, 1 ≤ s n) → Tendsto q atTop atTop →
      Law.Limit ν s q P → ∃ (C : ℝ → ℝ) (B : ℝ),
        Covariance.Radial P C B ∧ Covariance.Axis C ∧ AxisLimit ν s q C)
    (bounds : ∀ (s q : ℕ → ℕ) (P : FieldLaw 1), (∀ n, 1 ≤ s n) → Tendsto q atTop atTop →
      Law.Limit ν s q P → SeparatedTilts P ∧ Wick.HasLocalMoment P) :
    SmallAxis ν := by
  by_contra hb
  obtain ⟨a, s, q, ha, hs, hq, he⟩ := failure hb
  obtain ⟨φ, P, hφ, hl⟩ := extract s q hs hq
  have h₁ : ∀ n, 1 ≤ (s ∘ φ) n := fun _ => hs _
  have h₂ := hq.comp hφ.tendsto_atTop
  obtain ⟨C, _, hc, hax, hpt⟩ := data _ _ P h₁ h₂ hl
  have hp : 0 < C 1 := by
    have hu := ge_of_tendsto' (hpt.scaled_limit h₂ zero_lt_one) (fun n => he (φ n))
    simpa only [weighted, one_mul] using ha.trans_le hu
  obtain ⟨c, hle, hend⟩ := endpoint hc hax
  obtain ⟨s', q', hs', hq', hd⟩ := hpt.diagonal h₁ h₂ hend
  obtain ⟨ψ, P', hψ, hl'⟩ := extract s' q' hs' hq'
  have h₃ : ∀ n, 1 ≤ (s' ∘ ψ) n := fun _ => hs' _
  have h₄ := hq'.comp hψ.tendsto_atTop
  obtain ⟨C', _, hc', hax', hpt'⟩ := data _ _ P' h₃ h₄ hl'
  obtain ⟨ht, hm⟩ := bounds _ _ P' h₃ h₄ hl'
  exact no_positive_edges hν h₃ h₄ hl' hc' hax' ht hm (hp.trans_le hle)
    fun m b => tendsto_nhds_unique (hpt'.scaled_limit h₄ (edge_pos m b))
      ((hd m b).comp hψ.tendsto_atTop)

end Newton

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Compact
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Result
import Mathlib.Tactic

/-! The compact-parameter version of the discrete drift estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh MeasureTheory Filter

variable {ι Θ : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace Θ] [CompactSpace Θ]
    {b : ℝ} {a : Θ → Scalar ι} {Z : Θ → Vector ι}

namespace CompactFamily

theorem regular (h : CompactFamily b a Z) (hb : 0 < b) : Regular b a Z := by
  have hk := h.compact hb
  have hc := h.continuous
  refine ⟨h.space,h.field,h.temporal,h.temporalField,?_,?_⟩
  · obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
    have hp := le_max_left (0:ℝ) C
    refine ⟨_,hp,fun θ s hs x => ?_⟩
    have he := (hC (θ,⟨s,hs⟩,x)).trans (le_max_right 0 C)
    simp only [derivatives, Prod.norm_mk, max_le_iff, pi_norm_le_iff_of_nonneg hp,
      Real.norm_eq_abs] at he
    exact ⟨he.1,fun i => ⟨he.2.1 i,he.2.2.1 i,fun j =>
      ⟨he.2.2.2.1 i j,he.2.2.2.2 i j⟩⟩⟩
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (hk.uniformContinuous_of_continuous hc) ε hε
  refine ⟨δ / 2, half_pos hδ,fun θ s t hs ht x y hxy => ?_⟩
  have hd : dist ((θ,⟨t,ht⟩,y) : Domain Θ ι b) (θ,⟨s,hs⟩,x) < δ := by
    simp only [Prod.dist_eq, dist_self, Subtype.dist_eq, dist_eq_norm, Real.norm_eq_abs,
      max_lt_iff]
    exact ⟨hδ,by linarith [norm_nonneg (y - x)],by linarith [abs_nonneg (t - s)]⟩
  have he := (hu hd).le
  rw [dist_eq_norm] at he
  simp only [derivatives, Prod.sub_def, Prod.norm_mk, max_le_iff,
    pi_norm_le_iff_of_nonneg hε.le, Real.norm_eq_abs, Pi.sub_apply] at he
  exact ⟨he.1, fun i j => ⟨he.2.2.2.1 i j,he.2.2.2.2 i j⟩⟩

theorem eventually_error (h : CompactFamily b a Z) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : Θ,
      Integrable (fun W => (error (a θ) (Z θ) b n W) ^ 2) (law (2*n) ι (size b n)) ∧
      (∫ W, (error (a θ) (Z θ) b n W) ^ 2 ∂law (2*n) ι (size b n)) ≤ ε :=
  Ito.eventually_error hb (h.regular hb) hε

end CompactFamily

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end

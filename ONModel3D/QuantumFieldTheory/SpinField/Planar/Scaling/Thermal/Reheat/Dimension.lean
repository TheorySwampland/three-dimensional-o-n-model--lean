module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! On the infrared cluster set, the normalized profile has an intrinsic
value at every positive distance, continuous in the law. At a scaling law
one such value determines the magnetic dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter Infrared NonGaussian
open scoped Topology

variable {P Q : FieldLaw 2} {G : ℝ → ℝ} {s : ℕ → ℝ} {η Δ t : ℝ}

/-- This formula uses one unit of logarithmic time and the full-spin
normalization at distance one. -/
def axisDimension (Y : FieldLaw 2) : ℝ := -Real.log (profile Y (Real.exp 1)) / 2

theorem Orbit.ratio_at_limit (ho : Orbit P G η) (hs : Tendsto s atTop atTop)
    (hl : Tendsto (zoom P G ∘ s) atTop (𝓝 Q)) (ht : 0 < t) :
    Tendsto (fun i => G (t * s i) / G (s i)) atTop (𝓝 (profile Q t)) := by
  have := OrderedPhase.fieldLaw_t2Space 2
  refine tendsto_of_subseq_tendsto fun ψ hψ => ?_
  obtain ⟨φ, Y, hφ, hy, _, _, _, hr⟩ :=
    ho.extract ((hs.comp hψ).eventually_gt_atTop 0)
  have he : Y = Q := tendsto_nhds_unique hy.1 ((hl.comp hψ).comp hφ.tendsto_atTop)
  subst Y
  exact ⟨φ, hr _ ht⟩

theorem Orbit.cluster_strict (ho : Orbit P G η) (hQ : Q ∈ Infrared.cluster P G) :
    profile Q 1 = 1 ∧ Strict (profile Q) η := by
  obtain ⟨s, hs, hl⟩ := hQ
  exact ho.strict.limit (hs.eventually_gt_atTop 0) fun _ ht => ho.ratio_at_limit hs hl ht

theorem Orbit.continuousOn_profile (ho : Orbit P G η) (ht : 0 < t) :
    ContinuousOn (fun Y => profile Y t) (Infrared.cluster P G) :=
  (Infrared.topology_of_trajectory ho.trajectory).2 _ (fun r => G (t * r) / G r)
    fun _ _ hs hl => ho.ratio_at_limit hs hl ht

theorem Orbit.continuousOn_axisDimension (ho : Orbit P G η) :
    ContinuousOn axisDimension (Infrared.cluster P G) := by
  have hp (Y) (hY : Y ∈ Infrared.cluster P G) : profile Y (Real.exp 1) ≠ 0 :=
    ((ho.cluster_strict hY).2.positive _ (Real.exp_pos _)).ne'
  exact (((ho.continuousOn_profile (Real.exp_pos 1)).log hp).neg).div_const 2

theorem Orbit.axisDimension_eq (ho : Orbit P G η) (hQ : Q ∈ Infrared.cluster P G)
    (hd : Scales Q Δ) : axisDimension Q = Δ := by
  rw [axisDimension, ho.power hQ hd _ (Real.exp_pos 1), Real.log_rpow (Real.exp_pos 1),
    Real.log_exp]
  ring

theorem Orbit.dimension_unique (ho : Orbit P G η) (hQ : Q ∈ Infrared.cluster P G)
    (hd : Scales Q Δ) {Δ' : ℝ} (hd' : Scales Q Δ') : Δ = Δ' :=
  (ho.axisDimension_eq hQ hd).symm.trans (ho.axisDimension_eq hQ hd')

/-- Different endpoint laws may have different scaling dimensions.
Their distances to either boundary have one positive lower bound. -/
theorem Orbit.dimension_margin (ho : Orbit P G η)
    (hs : ∀ Y ∈ Infrared.cluster P G, ∃ d : ℝ, Scales Y d) :
    ∃ ε > (0 : ℝ), ∀ Y ∈ Infrared.cluster P G, ∀ d, Scales Y d →
      1 / 2 + ε ≤ d ∧ d + ε ≤ 3 / 4 := by
  let gap (Y : FieldLaw 2) := min (axisDimension Y - 1/2) (3/4 - axisDimension Y)
  have hc : ContinuousOn gap (Infrared.cluster P G) := by
    have h₁ : ContinuousOn (fun Y => axisDimension Y - 1/2) (Infrared.cluster P G) :=
      ho.continuousOn_axisDimension.sub continuousOn_const
    have h₂ : ContinuousOn (fun Y => 3/4 - axisDimension Y) (Infrared.cluster P G) :=
      continuousOn_const.sub ho.continuousOn_axisDimension
    exact h₁.inf h₂
  obtain ⟨Y, hY, hmin⟩ := ho.isCompact.exists_isMinOn ho.trajectory.nonempty hc
  refine ⟨gap Y, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := hs Y hY
    obtain ⟨s, _, hl⟩ := ho.realize hY
    obtain ⟨h₁, h₂⟩ := ho.dimension hl hd
    unfold gap
    rw [ho.axisDimension_eq hY hd]
    exact lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂)
  · intro Z hZ d hd
    have hh : gap Y ≤ min (axisDimension Z - 1/2) (3/4 - axisDimension Z) := hmin hZ
    rw [ho.axisDimension_eq hZ hd, le_min_iff] at hh
    constructor <;> linarith only [hh.1, hh.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end

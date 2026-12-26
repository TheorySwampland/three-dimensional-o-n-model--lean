module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Window

/-! The mesh is three dyadic steps finer than the box scale. A
fixed shift comparison keeps the density in a positive interval.
Equal widths then read each prescribed gap in the dyadic ratios. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

open Critical Scaling Scaling.Collision Split Filter

variable {ν : State}

theorem density {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    (h : Magnetic ν S z μ Δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop,
      c ≤ (z (step j)).val^2 * mass ν j ∧ (z (step j)).val^2 * mass ν j ≤ C := by
  obtain ⟨L,U,hL,hU,hd⟩ := h.density
  obtain ⟨K,hK,hshift⟩ := Split.shift h 3
  have hK' := zero_lt_one.trans_le hK
  refine ⟨L / K,K * U,div_pos hL hK',mul_pos hK' hU,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 3).eventually hd] with j hj
  obtain ⟨_,ha,hb,_⟩ := hshift j
  have hz := sq_nonneg (z (step j)).val
  constructor
  · rw [div_le_iff₀' hK',mul_left_comm]
    exact hj.1.trans (mul_le_mul_of_nonneg_left ha hz)
  · refine (mul_le_mul_of_nonneg_left hb hz).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hj.2 hK'.le

theorem test {μ : FieldLaw 2} {ρ : Fusion.Slope} {H : ℝ} (he : Estimates ν μ ρ H) :
    Gap.Test ν ρ H := by
  let f : Fin 2 → RealTest := fun _ => Fusion.profile
  have hf : ∀ i, IsProbabilityTest (f i) := fun _ =>
    ⟨Fusion.profile_unit.hasCompactSupport,Fusion.profile_unit.nonneg,Fusion.profile_unit.mass⟩
  have hxy : Critical.Interaction.radius (0 - Fusion.target) = 1 := by
    simp [Critical.Interaction.radius,Fusion.target,Pi.single_apply]
  obtain ⟨D,c,C,M,hD,hc,hC,hw⟩ := he 0 Fusion.target hxy f f hf hf
  refine ⟨c,C,M,hc,hC,fun m hm => ?_⟩
  have hD' := zero_lt_one.trans_le hD
  let u : Spacing := ⟨D / (2 : ℝ)^m,div_pos hD' (pow_pos zero_lt_two _)⟩
  have hu : Width D m u := by
    have heq : (2 : ℝ)^m * u.val = D := mul_div_cancel₀ _ (by positivity)
    rw [Width,heq]
    exact ⟨le_rfl,le_mul_of_one_le_left hD'.le one_le_two⟩
  obtain ⟨a,ha,hb⟩ := hw m m hm hm u u hu hu
  refine ⟨fun i => a (i+m),_,ha.comp (tendsto_add_atTop_nat m),?_⟩
  filter_upwards [(tendsto_add_atTop_nat m).eventually hb] with i hi
  simp only [Price,Nat.add_sub_cancel] at hi
  rw [sq]
  exact ⟨hi.1,fun hr => hi.2 hr hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

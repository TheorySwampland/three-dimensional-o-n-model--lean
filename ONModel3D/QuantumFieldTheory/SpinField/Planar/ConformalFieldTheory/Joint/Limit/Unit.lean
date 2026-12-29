module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Growing

/-!
# Units of a magnetic pair at a fixed physical width

A lattice displacement with a nonzero physical limit has a limiting
direction and length. The two-point function at this displacement then
fixes the magnetic unit of the pair. A factor tending to one does not
affect a negligible error.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Current.Lattice.PointSplitting (displacement direction reach)
open Joint.Compact (Tame Negligible)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a : ℕ → Spacing}
    {ξ : ℕ → Site} {u : Point 2}

/-- Physical supports of two sequences can be combined. -/
theorem support_add {X Y : ℕ → Observable} {r q : ℕ → ℕ}
    (hr : Tendsto (fun k => (a k).val * (r k : ℝ)) atTop (𝓝 0))
    (hq : Tendsto (fun k => (a k).val * (q k : ℝ)) atTop (𝓝 0))
    (hX : ∀ k, DependsOn (X k) (box (r k) : Set Site))
    (hY : ∀ k, DependsOn (Y k) (box (q k) : Set Site)) :
    ∃ s : ℕ → ℕ, Tendsto (fun k => (a k).val * (s k : ℝ)) atTop (𝓝 0) ∧
      ∀ k, DependsOn (X k) (box (s k) : Set Site) ∧ DependsOn (Y k) (box (s k) : Set Site) := by
  refine ⟨fun k => r k + q k, ?_, fun k =>
    ⟨dependsOn_box_mono (Nat.le_add_right _ _) (hX k),
      dependsOn_box_mono (Nat.le_add_left _ _) (hY k)⟩⟩
  have h := hr.add hq
  rw [add_zero] at h
  refine h.congr fun k => ?_
  push_cast
  ring

/-- A slowly varying factor with limit one can be absorbed. -/
theorem negligible_rescale {X Y : ℕ → Observable} (hY : Tame a Y)
    (h : Negligible a fun k => X k - Y k) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 1)) :
    Negligible a fun k => t k • X k - Y k := by
  have hX : Tame a X := hY.of_sub h
  obtain ⟨r, hr, hs⟩ := hX.support
  obtain ⟨q, hq, hs'⟩ := hY.support
  refine Negligible.of_vanish (fun k => ((hX.bounded k).smul _).sub (hY.bounded k)) ?_ ?_
  · obtain ⟨p, hp, hd⟩ := support_add hr hq hs hs'
    refine ⟨p, hp, fun k σ τ he => ?_⟩
    simp only [Pi.sub_apply, Pi.smul_apply, (hd k).1 he, (hd k).2 he]
  · intro ρ p hρ hp
    obtain ⟨E, hE⟩ := hY.prediction ρ p hρ hp
    have h₁ := ht.abs.mul (h.vanish ρ p hρ hp)
    have h₂ := ((ht.sub_const 1).abs).mul_const E
    have h₃ := h₁.add h₂
    simp only [mul_zero, sub_self, abs_zero, zero_mul, add_zero] at h₃
    refine squeeze_zero' (.of_forall fun k => prediction_nonneg _ _) ?_ h₃
    filter_upwards [hE] with k hk
    have hb := Calibrated.prediction_recombine (hX.bounded k) (hY.bounded k) (t k) 1 (p k)
    rw [one_smul, mul_one] at hb
    exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hk (abs_nonneg _)))

theorem position_displacement (b : Spacing) (ξ : Site) :
    position b ξ = b.val • displacement ξ := rfl

theorem radius_position (b : Spacing) (ξ : Site) :
    radius (position b ξ) = b.val * radius (displacement ξ) := by
  rw [position_displacement, Stress.Geometry.radius_smul b.property.le]

theorem length_tendsto (hξ : Tendsto (fun k => position (a k) (ξ k)) atTop (𝓝 u)) :
    Tendsto (fun k => (a k).val * radius (displacement (ξ k))) atTop (𝓝 (radius u)) := by
  refine ((Stress.Geometry.continuous_radius.tendsto u).comp hξ).congr fun k => ?_
  exact radius_position _ _

/-- A fixed physical length contains more and more lattice steps. -/
theorem length_atTop (ha : Vanishing a) (hu : u ≠ 0)
    (hξ : Tendsto (fun k => position (a k) (ξ k)) atTop (𝓝 u)) :
    Tendsto (fun k => radius (displacement (ξ k))) atTop atTop := by
  have hi : Tendsto (fun k => (a k).val⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ha, .of_forall fun k => (a k).property⟩)
  refine (hi.atTop_mul_pos (Stress.Geometry.radius_pos hu) (length_tendsto hξ)).congr fun k => ?_
  rw [← mul_assoc, inv_mul_cancel₀ (a k).property.ne', one_mul]

theorem direction_tendsto (hu : u ≠ 0)
    (hξ : Tendsto (fun k => position (a k) (ξ k)) atTop (𝓝 u)) :
    Tendsto (fun k => direction (ξ k)) atTop (𝓝 ((radius u)⁻¹ • u)) := by
  refine (((length_tendsto hξ).inv₀ (Stress.Geometry.radius_pos hu).ne').smul hξ).congr
    fun k => ?_
  rw [position_displacement, smul_smul, direction, mul_inv, mul_right_comm,
    inv_mul_cancel₀ (a k).property.ne', one_mul]

/-- The magnetic unit at a fixed physical displacement in any direction. -/
theorem twoPoint_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a) (hu : u ≠ 0)
    (hξ : Tendsto (fun k => position (a k) (ξ k)) atTop (𝓝 u)) :
    Tendsto (fun k => (z (a k)).val ^ 2 * twoPoint ν (ξ k)) atTop
      (𝓝 (2 * radius u ^ (-2 * Δ))) := by
  have hi : Function.Injective ![(0 : Point 2), u] := by
    intro j l hjl
    fin_cases j <;> fin_cases l <;> simp_all [eq_comm]
  have hx : Tendsto (fun k => position (a k) ∘ ![(0 : Site), ξ k]) atTop (𝓝 ![0, u]) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    fin_cases j
    · refine tendsto_const_nhds.congr fun k => ?_
      funext m
      simp [position]
    · exact hξ
  have hl (c : Fin 2) := spinKernelLimit_of_conformal hν hS h 2 ![c, c] _ hi _ ha _ hx
  have hk (c : Fin 2) : K 2 ![c, c] ![0, u] = radius u ^ (-2 * Δ) := by
    refine (h.normalization c c 0 u hu.symm).trans ((ite_eq_left rfl).trans ?_)
    change radius (0 - u) ^ (-2 * Δ) = _
    rw [zero_sub, Stress.Geometry.radius_neg]
  have hs := (hl 0).add (hl 1)
  have he := (congrArg₂ (· + ·) (hk 0) (hk 1)).trans (two_mul _).symm
  refine (hs.mono_right (le_of_eq (congrArg 𝓝 he))).congr fun k => ?_
  rw [Current.Lattice.PointSplitting.twoPoint_sum, mul_add]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit
end

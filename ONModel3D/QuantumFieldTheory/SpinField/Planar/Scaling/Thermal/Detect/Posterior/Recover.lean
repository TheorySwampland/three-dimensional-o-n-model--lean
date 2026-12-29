module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Grow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Raise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Recenter

/-! The sixth moment of the resampled source decays with the power of its
predictions, with constants common to all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Posterior

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Posterior
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}

open Displacement.Odd (width)

variable {ι : Type} [Fintype ι] {c : ι → Site} {U V δ : ℝ} {d b : ℕ}

theorem Grid.band (h : Grid β p U V r s c X) (hX : Local r X) :
    Band β s U (fun i => (size ι p r s)⁻¹ • shift (c i) X) := by
  have hr := h.radius
  refine ⟨fun i => (((hX.translate (h.centers i)).mono (by omega)).smul _), ?_⟩
  intro w hw
  have hh := h.twelfth w hw
  rw [normalized, Posterior.reading, Finset.smul_sum] at hh
  simpa only [smul_comm ((size ι p r s)⁻¹)] using hh

theorem Grid.select [Coupling β] [Nonempty ι] (h : Grid β p U V r s c X) (hX : Local r X)
    (hC : Costs β b C A) (hr : b ≤ r) :
    normMoment β (2 * reach s) 6 (Report.wall β (2 * reach s) X) ≤
      C * (spending C A U 10 * ((r:ℝ)/s)^p)^6 := by
  have hr' : 0 < r := by have := hC.lower; omega
  have hs := hr.trans h.radius
  have h₀ := size_pos (ι := ι) p hr' (hr'.trans_le h.radius)
  obtain ⟨a,ha,hb,hh⟩ := (h.band hX).iterate hC hs 10 le_rfl
  obtain ⟨i,hi⟩ := choose hb
  have hx : c i ∈ box (reach s) :=
    Cut.box_subset ((Nat.sub_le _ _).trans (reach_le _)) (h.centers i)
  have hl : Local (reach s) (shift (c i) X) := by
    have := h.radius
    exact (hX.translate (h.centers i)).mono (le_trans (by omega) (reach_le s))
  have hu : level β (reach s) 12 (a i) (Report.wall β (reach s) ((size ι p r s)⁻¹ • shift
      (c i) X)) ≤ 1 :=
    hh i
  rw [wall_coeff] at hu
  have h₁ := level_le (ha i) hu
  rw [normMoment_smul, abs_of_pos (inv_pos.mpr h₀), inv_pow, inv_mul_le_iff₀ (pow_pos h₀ _),
    ← mul_pow] at h₁
  have h₂ : size ι p r s * a i ≤ spending C A U 10 * ((r:ℝ)/s)^p := by
    rw [size, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hi (by positivity)
  refine (hC.recenter (hs.trans (reach_le _)) hx hX.bounded hl).trans ?_
  exact mul_le_mul_of_nonneg_left (h₁.trans
    (pow_le_pow_left₀ (mul_pos h₀ (ha i)).le h₂ 6)) hC.pos.le

/-- Uniform sixth moment at a sequence of separated walls. -/
theorem sixth (ht : Current.BoundedTwist) (hp : p < 3/2) (K : ℝ) :
    ∃ b d : ℕ, 0 < b ∧ ∃ C T : ℝ, 0 < C ∧ 0 < T ∧
      ∀ β : ℝ, Coupling β → ∀ (r n : ℕ), b ≤ r → ∀ X : Observable, Source β p K r X →
        let s := width d ^ n * r
        normMoment β (2 * reach s) 6 (Report.wall β (2 * reach s) X) ≤ C * (T * ((r:ℝ)/s)^p)^6 := by
  obtain ⟨b,C,A,hC⟩ := costs ht
  have h₀ := hC NonGaussian.betaChi ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩
  obtain ⟨d,U,V,δ,hB⟩ := budget h₀.pos hp K
  have hu : 0 ≤ U := (show 0 ≤ K^12 by positivity).trans hB.base_twelve
  refine ⟨b,d, by have := h₀.lower; omega, C, spending C A U 10, h₀.pos,
    spending_pos h₀.pos h₀.exterior_pos hu _, ?_⟩
  intro β _ r n hr X hX
  obtain ⟨I,hI,hN,c,h⟩ := array hX (hC β inferInstance) hr hB n
  exact h.select hX.toLocal (hC β inferInstance) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Posterior
end

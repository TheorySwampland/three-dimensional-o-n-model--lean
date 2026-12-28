module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Grow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Raise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Recenter

/-!
# Selecting a center and restoring the original prediction

The bounds on the entire array allow one site with small sixth
moment. Moving the prediction back to the origin costs one more
fixed-ratio comparison.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}


open Displacement.Report (wall)
open Displacement.Odd (width)

variable {ι : Type} [Fintype ι] {c : ι → Site} {U V δ : ℝ} {d b : ℕ}

theorem Grid.band (h : Grid p U V r s c X) (hX : Local r X) :
    Band s U (fun i => (size ι p r s)⁻¹ • shift (c i) X) := by
  have hr := h.radius
  refine ⟨fun i => (((hX.translate (h.centers i)).mono (by omega)).smul _), ?_⟩
  intro w hw
  have hh := h.twelfth w hw
  rw [normalized, reading, Finset.smul_sum] at hh
  simpa only [smul_comm ((size ι p r s)⁻¹)] using hh

theorem choose [Nonempty ι] {a : ι → ℝ} (ha : (∑ i, a i) ≤ A) :
    ∃ i, Fintype.card ι * a i ≤ A := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  refine ⟨i, le_trans ?_ ha⟩
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using Finset.sum_le_sum hi

def reach (s : ℕ) := 16^11*s

theorem reach_le (s : ℕ) : s ≤ reach s := Nat.le_mul_of_pos_left _ (by decide)

theorem Grid.select [Nonempty ι] (h : Grid p U V r s c X) (hX : Local r X)
    (hC : Costs b C A) (hr : b ≤ r) :
    normMoment (2 * reach s) 6 (wall (2 * reach s) X) ≤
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
  have hu : level (reach s) 12 (a i) (wall (reach s) ((size ι p r s)⁻¹ • shift (c i) X)) ≤ 1 :=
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
      ∀ (r n : ℕ), b ≤ r → ∀ X : Observable, Source p K r X →
        let s := width d ^ n * r
        normMoment (2 * reach s) 6 (wall (2 * reach s) X) ≤ C * (T * ((r:ℝ)/s)^p)^6 := by
  obtain ⟨b,C,A,hC⟩ := costs ht
  obtain ⟨d,U,V,δ,hB⟩ := budget hC.pos hp K
  have hu : 0 ≤ U := (show 0 ≤ K^12 by positivity).trans hB.base_twelve
  refine ⟨b,d, by have := hC.lower; omega, C, spending C A U 10, hC.pos,
    spending_pos hC.pos hC.exterior_pos hu _, ?_⟩
  intro r n hr X hX
  obtain ⟨I,hI,hN,c,h⟩ := array hX hC hr hB n
  exact h.select hX.toLocal hC hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior
end

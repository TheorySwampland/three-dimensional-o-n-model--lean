module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance.Lattice
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance.Neutral
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Retained
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Holder

/-! Uniform comparison for translates of a neutral local character
tested against any nonnegative finite combination of cosine words.
The aligned evaluation is the sum of the coefficients of the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance

open PhaseDiagram Synchronous
open QuantumFieldTheory.SpinField.NonGaussian.Bridge

variable {β δ : ℝ}

private theorem aligned_cosine (p : XY.Charge Site) : cosine p XY.aligned = 1 := by
  have h : XY.points Site XY.aligned = 1 := by funext x; exact XY.point_axis
  rw [cosine_apply,h,map_one]
  simp [XY.re]

private theorem aligned_nonneg {X : Reading} (hX : IsTest X) : 0 ≤ X XY.aligned := by
  induction hX with
  | zero => exact le_rfl
  | add _ _ ih ij => exact add_nonneg ih ij
  | smul hc _ ih => exact mul_nonneg hc ih
  | cosine p => exact zero_le_one.trans_eq (aligned_cosine p).symm

private theorem add_bound {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hδ : 0 < δ) (hδ' : δ < 1) :
    a ^ δ * s ^ (1-δ) + b ^ δ * t ^ (1-δ) ≤ (a+b) ^ δ * (s+t) ^ (1-δ) := by
  have h₁ (i : Fin 2) (_ : i ∈ Finset.univ) : 0 ≤ ![a,b] i := by
    fin_cases i <;> assumption
  have h₂ (i : Fin 2) (_ : i ∈ Finset.univ) : 0 ≤ ![s,t] i := by
    fin_cases i <;> assumption
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using
    Stiffness.Geometry.holder_split hδ (sub_pos.mpr hδ') (by ring) h₁ h₂

theorem weighted (hb : 0 < β) (L : Finset LatticeBond) (m : Separation.Counts L) :
    Response.Improve β (Separation.sector L m) L := by
  intro δ hδ hδ'
  have hC := price_pos hb hδ m
  refine ⟨price β δ m,hC,fun x X hX => ?_⟩
  let p := Arm.relabel (x + ·) (Separation.sector L m)
  let B := L.image (fun e => (x + e.1, e.2))
  change cov (XY.freeState β) X (cosine p) ≤
    price β δ m * (X XY.aligned) ^ δ * Response.raw X β B ^ (1-δ)
  induction hX with
  | zero => simp [cov,Real.zero_rpow hδ.ne']
  | @add X Y hX hY ih ij =>
    have he : cov (XY.freeState β) (X + Y) (cosine p) =
        cov (XY.freeState β) X (cosine p) + cov (XY.freeState β) Y (cosine p) := by
      simp only [cov,add_mul,map_add]
      ring
    rw [he,ContinuousMap.add_apply,Response.raw_add]
    refine (add_le_add ih ij).trans ?_
    simp only [mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left
      (add_bound (aligned_nonneg hX) (aligned_nonneg hY)
        (Response.raw_nonneg hX hb.le B) (Response.raw_nonneg hY hb.le B) hδ hδ') hC.le
  | @smul c X hc hX ih =>
    have he : cov (XY.freeState β) (c • X) (cosine p) =
        c * cov (XY.freeState β) X (cosine p) := by
      simp only [cov,smul_mul_assoc,map_smul,smul_eq_mul,mul_assoc,mul_sub]
    rw [he,ContinuousMap.smul_apply,smul_eq_mul,Response.raw_smul,
      Real.mul_rpow hc (aligned_nonneg hX),Real.mul_rpow hc (Response.raw_nonneg hX hb.le B)]
    refine (mul_le_mul_of_nonneg_left ih hc).trans_eq ?_
    have hw : c ^ δ * c ^ (1-δ) = c := by
      rw [← Real.rpow_add' hc (by ring_nf; exact one_ne_zero),add_sub_cancel,Real.rpow_one]
    calc
      _ = (c ^ δ * c ^ (1-δ)) *
          (price β δ m * X XY.aligned ^ δ * Response.raw X β B ^ (1-δ)) := by rw [hw]
      _ = _ := by ring
  | cosine q =>
    rw [aligned_cosine,Real.one_rpow,mul_one]
    exact bound L x hb hδ hδ' m q

/-- A single fixed set of nearest-neighbour edges works for every
loss exponent, all translations and all nonnegative outer tests. -/
theorem neutral (hb : 0 < β) (p : XY.Charge Site) (hp : ∀ b : Circle, p (fun _ => b) = 1) :
    ∃ L : Finset LatticeBond, Response.Improve β p L := by
  obtain ⟨L,m,hm⟩ := representation p hp
  exact ⟨L,hm ▸ weighted hb L m⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance
end

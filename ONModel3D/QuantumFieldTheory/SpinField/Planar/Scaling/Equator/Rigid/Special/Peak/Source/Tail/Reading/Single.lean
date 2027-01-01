module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Reading.Choice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay the two physical readings on the same wall. Only a positive real field is required for the error and the size estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}


open Cloud (leg)
variable {j : Site}

theorem physical (h : Line F S a l q x b u v z f 0 ω)
    (hj : j ∈ ({0,z} : Finset Site)) (hw : w ∈ Icc l b) :
    Paid (F.region j (S.T.margin*b)) (F.site f)
      (leg F a w j f ω) (S.full*b^(-(4:ℝ))) := by
  have hf := h.segment.positive 0 (by norm_num)
  have hg := h.regular 0 (by norm_num) j hj
  simp only [affine,zero_smul,add_zero] at hf hg
  exact (Expansion.comparison h.slice h.ready rfl h.small S.exponent h.slow S.edge
    S.pos hf S.holder hg (h.unit _ hj) hw).1

theorem pair_le (h : Line F S a l q x b u v z f 0 ω) :
    |F.pair u v z f ω / a^2| ≤ S.N * (S.full*b^(-(4:ℝ))) * (S.full*b^(-(4:ℝ))) := by
  have hp := h.pairing 0 (by norm_num)
  simp only [affine,zero_smul,add_zero] at hp
  rw [Cloud.pair_leg]
  exact hp.cov (physical h (by simp) h.left) (physical h (by simp) h.right)

theorem charged (h : Short S b ε A R)
    (hv : R^(-A) ∈ Icc l b)
    (hl : Line F S a l q x b u v z (affine f g (t/2)) 0 ω) :
    |adjusted F a u v z f g ω 0 (R^(-A)) t - Expansion.weighted F a u v z f g ω 0 t| ≤ R^(-(20:ℝ)) ∧
      |Expansion.weighted F a u v z f g ω 0 t| ≤ R^(3*ε) := by
  have hh := hl.error hv (by norm_num : |(0:ℝ)| ≤ 1/2) le_rfl 0
  have hm := hl.segment.mass 0 (by norm_num)
  have hp := hl.segment.positive 0 (by norm_num)
  rw [show affine (affine f g (t/2)) 0 0 = affine f g (t/2) by simp [affine]] at hm hp
  refine ⟨?_,?_⟩
  · simpa only [adjusted,Expansion.weighted,Expansion.response,affine,smul_zero,add_zero]
      using hh.trans h.error_le
  have h₀ := zero_le_one.trans (Frame.mass_one S.P.free hl.ready.smooth
    hp.toCompactSource hp.nonneg)
  rw [Expansion.weighted,sub_zero,Expansion.response,abs_mul,abs_of_nonneg (sq_nonneg (F.mass _))]
  exact (mul_le_mul (pair_le hl) (pow_le_pow_left₀ h₀ hm 2)
    (sq_nonneg _) ((abs_nonneg _).trans (pair_le hl))).trans h.size

theorem pair_of_weight (h : Line F S a l q x b u v z (affine f g (t/2)) 0 ω) :
    |F.pair u v z (affine f g (t/2)) ω / a^2| ≤ |Expansion.weighted F a u v z f g ω 0 t| := by
  have hp := h.segment.positive 0 (by norm_num)
  rw [show affine (affine f g (t/2)) 0 0 = affine f g (t/2) by simp [affine]] at hp
  rw [Expansion.weighted,sub_zero,Expansion.response,abs_mul,abs_of_nonneg (sq_nonneg (F.mass _))]
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀
    (Frame.mass_one S.P.free h.ready.smooth hp.toCompactSource hp.nonneg))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end

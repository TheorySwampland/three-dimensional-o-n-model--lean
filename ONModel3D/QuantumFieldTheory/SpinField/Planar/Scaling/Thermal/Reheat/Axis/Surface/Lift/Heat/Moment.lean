module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Heat.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Heat.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Heat.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.WordBound
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Algebra.BigOperators.Fin

/-! Spaced covariance rows control the products of squared readings
on a single probability space, independently of their cutoff heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical Collision Filter MeasureTheory NonGaussian
open Critical.Rotation (Plane)
open Recovery.Plane (space)
open Selection.Letter.Packet.Field.Annulus (move)
open Equator.Rigid (line)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin
open Equator.Rigid.Special.Axis.Probe (placed placed_apply placed_nonneg row_bound bounded_limit)
open Equator.Rigid.Special.Axis.Transfer (planePair tail)
open NonGaussian.Charge.Truncation (clip continuous_clip abs_clip abs_clip_le)
open scoped ContDiff Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c A : ℝ}
    (hS : IsRawField S) (hg : Growth η c A) (hη : 0 < η) (hc : 0 < c)
    (hA : 0 < A) (hQ : Q ∈ family S) (hline : Strict (line Q) η)
variable {M : MomentFamily 2} {X : Field 2 → ℝ} {Y : space Q}
    {ψ : Plane → ℝ} {s : ℝ} {i : Fin (2 : ℕ+)}

include hS hQ in
private theorem subsequence {F : ℕ → RealTest} (hm : RepresentsMoments Q M)
    (hY : Tendsto (fun n => Color.fieldLeg hm i (F n)) atTop (𝓝 Y.val))
    (hx : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ)) {k : ℕ} (t : Fin k → ℝ) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∀ᵐ w ∂Q.toMeasure, ∀ j,
        Tendsto (fun n => w (componentTest i (placed (F (u n)) (t j)))) atTop
          (𝓝 (X (move (Pi.single 0 (t j)) w))) := by
  have he := (tendstoInMeasure_of_tendsto_Lp hY).congr
    (fun n => Color.fieldLeg_apply hm i (F n)) hx
  obtain ⟨u,hu,hae⟩ := he.exists_seq_tendsto_ae
  refine ⟨u,hu,ae_all_iff.mpr fun j => ?_⟩
  filter_upwards [(stationary hS hQ (Pi.single 0 (t j))).quasiMeasurePreserving.ae hae]
    with w hw
  have ht := (Complex.continuous_re.tendsto _).comp hw
  simp only [Complex.ofReal_re] at ht
  exact ht.congr fun n => (placed_apply i (F (u n)) (t j) w).symm

variable (hn : ∀ x, 0 ≤ ψ x) (hs : 0 < s)

include hS hg hη hc hA hQ hline

include hn hs in
theorem rate_nonneg : 0 ≤ Probe.rate Q ψ s :=
  mul_nonneg zero_le_two (add_nonneg (planePair_nonneg hS hg hη hc hA hQ hn _)
    (mul_nonneg (sq_nonneg _) (tail_nonneg hline hs)))

include hn hs in
private theorem absolute_moments (hm : RepresentsMoments Q M)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hY : Tendsto (fun n => Color.fieldLeg hm i (slabTest n hψ hψc)) atTop (𝓝 Y.val))
    (hx : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ))
    {B : ℝ → ℝ} {L K : ℝ} (hB : Continuous B) (hk : ∀ x, |B x| ≤ K)
    (hL : 0 ≤ L) (hb : ∀ x, |B x| ≤ L*x^2) (k : ℕ) :
    (∫ w, ∏ j ∈ Finset.range k,
      |B (X (move (Pi.single 0 (s+2*s*(j:ℝ))) w))| ∂Q.toMeasure) ≤ (L * Probe.rate Q ψ s)^k := by
  let t (j : Fin k) := s+2*s*(j.val:ℝ)
  let C (j l : Fin k) := planePair Q ψ ψ (t l - t j)
  let R := planePair Q ψ ψ 0 + (∫ x, ψ x)^2 * tail Q s
  have hR : 0 ≤ R := add_nonneg (planePair_nonneg hS hg hη hc hA hQ hn _)
    (mul_nonneg (sq_nonneg _) (tail_nonneg hline hs))
  have hr (j : Fin k) : ∑ l, C j l ≤ R := by
    refine row_bound (tail_summable hline hs)
      (tail_term_nonneg hline hs) (sq_nonneg _) (fun l => ?_) (fun l m hne => ?_) j
    · simp only [C,sub_self,le_refl]
    exact planePair_step_bound hS hg hη hc hA hQ hline hψ.continuous hψc hn hs
      (fun he => hne (Fin.ext he))
  obtain ⟨u,hu,he⟩ := subsequence hS hQ hm hY hx t
  have hc' (j l : Fin k) := (slab_cov hS hg hη hc hA hQ hline hm hψ hψc t j l).comp
    hu.tendsto_atTop
  have hd' := bounded_limit (F := fun n j => placed (slabTest (u n) hψ hψc) (t j))
    hm (wordBound hS hQ) (fun _ _ => placed_nonneg hψ hψc hn _ _) he
    hc' (fun j l => planePair_nonneg hS hg hη hc hA hQ hn _) hR hr hB hk hL hb
  simp_rw [← Fin.prod_univ_eq_prod_range]
  exact hd'

theorem middle_square {hm : RepresentsMoments Q M} (T : Probe.Traces hm) (b : Cut)
    {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (∫ w, (middle T b s n w)^2 ∂Q.toMeasure) ≤ (Probe.rate Q b.letter.plane s)^n := by
  have hb (x : ℝ) : |clip b.c x ^ 2| ≤ b.c^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((abs_clip b.pos.le _).trans (le_abs_self _))
  have hz (x : ℝ) : |clip b.c x ^ 2| ≤ 1*x^2 := by
    rw [abs_of_nonneg (sq_nonneg _),one_mul]
    exact sq_le_sq.mpr (abs_clip_le b.pos.le _)
  have h := absolute_moments hS hg hη hc hA hQ hline b.letter.plane_nonneg hs hm
    b.letter.plane_smooth b.letter.plane_compact
    (T.limit b.letter.color b.letter.level b.letter.point.2)
    (T.real b.letter.color b.letter.level b.letter.point.2)
    ((continuous_clip b.c).pow 2) hb zero_le_one hz n
  have he (x : ℝ) : |x^2| = x^2 := abs_of_nonneg (sq_nonneg x)
  simpa only [middle,← Finset.prod_pow,Pi.pow_apply,he,one_mul] using! h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end

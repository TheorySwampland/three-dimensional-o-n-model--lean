module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Heat.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Color.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Scalar.Step
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! A uniform geometric bound on absolute moments at equally spaced
times, for either magnetic component and its actual time-zero trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Collision Filter MeasureTheory NonGaussian Margin
open Critical.Rotation (Plane)
open Recovery.Plane (stationary space)
open Selection.Letter.Packet.Field.Annulus (move)
open Transfer (planePair tail)
open scoped ContDiff Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2} {X : Field 2 → ℝ} {Y : space Q}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {z : Spacing → Spacing} {ψ : Plane → ℝ} {s : ℝ} {i : Fin (2 : ℕ+)}

def rate (Q : FieldLaw 2) (ψ : Plane → ℝ) (s : ℝ) : ℝ :=
  2 * (planePair Q ψ ψ 0 + (∫ x, ψ x)^2 * tail Q s)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))

include hν hS ha hl in
theorem subsequence {F : ℕ → RealTest} (hm : RepresentsMoments Q M)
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
  filter_upwards [(stationary hν hS ha hl (Pi.single 0 (t j))).quasiMeasurePreserving.ae hae]
    with w hw
  have ht := (Complex.continuous_re.tendsto _).comp hw
  simp only [Complex.ofReal_re] at ht
  exact ht.congr fun n => (placed_apply i (F (u n)) (t j) w).symm

variable (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hn : ∀ x, 0 ≤ ψ x) (hs : 0 < s)

include hν hS hp hQ hn hs

theorem rate_nonneg : 0 ≤ rate Q ψ s :=
  mul_nonneg zero_le_two (add_nonneg (Transfer.planePair_nonneg hν hS hp hQ hn _)
    (mul_nonneg (sq_nonneg _) (Transfer.tail_nonneg hν hS hp hQ hs)))

include ha hl in
theorem absolute_moments (hm : RepresentsMoments Q M)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hY : Tendsto (fun n => Color.fieldLeg hm i (slabTest n hψ hc)) atTop (𝓝 Y.val))
    (hx : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ))
    {B : ℝ → ℝ} {L K : ℝ} (hB : Continuous B) (hk : ∀ x, |B x| ≤ K)
    (hL : 0 ≤ L) (hb : ∀ x, |B x| ≤ L*x^2) (k : ℕ) :
    (∫ w, ∏ j ∈ Finset.range k,
      |B (X (move (Pi.single 0 (s+2*s*(j:ℝ))) w))| ∂Q.toMeasure) ≤ (L * rate Q ψ s)^k := by
  let t (j : Fin k) := s+2*s*(j.val:ℝ)
  let C (j l : Fin k) := planePair Q ψ ψ (t l - t j)
  let R := planePair Q ψ ψ 0 + (∫ x, ψ x)^2 * tail Q s
  have hR : 0 ≤ R := add_nonneg (Transfer.planePair_nonneg hν hS hp hQ hn _)
    (mul_nonneg (sq_nonneg _) (Transfer.tail_nonneg hν hS hp hQ hs))
  have hr (j : Fin k) : ∑ l, C j l ≤ R := by
    refine row_bound (Transfer.tail_summable hν hS hp hQ hs)
      (Transfer.tail_term_nonneg hν hS hp hQ hs) (sq_nonneg _) (fun l => ?_) (fun l m hne => ?_) j
    · simp only [C,sub_self,le_refl]
    exact Transfer.planePair_step_bound hν hS hp hQ hψ.continuous hc hn hs
      (fun he => hne (Fin.ext he))
  obtain ⟨u,hu,he⟩ := subsequence hν hS ha hl hm hY hx t
  have hc' (j l : Fin k) := (slab_cov hν hS ha hl hp hQ hm hψ hc t j l).comp
    hu.tendsto_atTop
  have hd' := bounded_limit (F := fun n j => placed (slabTest (u n) hψ hc) (t j))
    hm (Thermal.Bond.cluster_wick hν hS hp hQ) (fun _ _ => placed_nonneg hψ hc hn _ _) he
    hc' (fun j l => Transfer.planePair_nonneg hν hS hp hQ hn _) hR hr hB hk hL hb
  simp_rw [← Fin.prod_univ_eq_prod_range]
  exact hd'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end

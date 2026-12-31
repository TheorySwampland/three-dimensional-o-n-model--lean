module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Local.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Window
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith

/-! Jensen's inequality combines the patch prices before taking
the infinite-volume limit. The background is not truncated to
the support of the perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Local

open NonGaussian Filter MeasureTheory Real Set StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)

open Expansion (affine)
open scoped Topology

variable {t C : ℝ} {S : Finset Site} {F : Frame} {f g : Point 2 → ℝ}

private theorem average (hn : 0 < (S.card : ℝ)) (ht : |t| ≤ 1)
    {X : Site → Observable} {z : ℝ} {σ : SpinConfiguration 2}
    (he : ∑ x ∈ S, X x σ = S.card * z) :
    exp (t*z) ≤ ∑ x ∈ S, (S.card : ℝ)⁻¹ * Price.envelope 1 (X x) σ := by
  have hc := convexOn_exp.map_sum_le (t := S) (w := fun _ => (S.card : ℝ)⁻¹)
    (p := fun x => t * X x σ) (fun _ _ => (inv_pos.mpr hn).le)
    (by rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ hn.ne']) fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul] at hc
  rw [← Finset.mul_sum,← Finset.mul_sum,he,mul_left_comm t,inv_mul_cancel_left₀ hn.ne'] at hc
  refine hc.trans (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Price.envelope,div_one,exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (abs_nonneg _)

theorem combine (hn : 0 < (S.card : ℝ)) (ht : |t| ≤ 1)
    (hρ : 0 < F.ρ) (hf : CompactSource f) (hg : CompactSource g)
    {D : Finset Site} (hd : F.CoversField f D) {X : Site → Observable}
    (hb : ∀ x, IsBoundedObservable (X x))
    (he : ∀ σ, ∑ x ∈ S, X x σ = S.card * F.field g σ)
    (hc : ∀ x, Price.mean D (F.site f) (Price.envelope 1 (X x)) ≤ C) :
    (∫ σ, F.weight (affine f g t) σ ∂(Report.freeLaw D).toMeasure) ≤
      C * Price.mass D (F.site f) := by
  let Y (x : Site) (σ : SpinConfiguration 2) :=
    (S.card : ℝ)⁻¹ * (Price.envelope 1 (X x) σ * F.weight f σ)
  have hi (x : Site) (_ : x ∈ S) : Integrable (Y x) (Report.freeLaw D).toMeasure :=
    (((Price.envelope_bounded (hb x) 1).mul (Frame.covered_weight hρ hf)).integrable _).const_mul _
  refine (integral_mono ((Frame.covered_weight hρ (Expansion.compact hf hg t)).integrable _)
    (integrable_finsetSum _ hi) ?_).trans ?_
  · intro σ
    rw [Expansion.weight hρ hf hg,mul_comm]
    simp only [Y,← mul_assoc,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (average hn ht (he σ)) (exp_pos _).le
  rw [integral_finsetSum _ hi]
  refine (Finset.sum_le_sum (g := fun _ => (S.card : ℝ)⁻¹ * (C * Price.mass D (F.site f)))
    fun x _ => ?_).trans_eq ?_
  · specialize hc x
    rw [Price.mean_eq,div_le_iff₀ (Price.mass_pos ..)] at hc
    unfold Y
    rw [integral_const_mul,hd.weight_eq hρ hf.integrable]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel_left₀ hn.ne']

theorem physical (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : CompactSource f) (hg : CompactSource g) {s n : ℕ} (hs : 0 < s)
    (hn : 0 < ((box n).card : ℝ)) (ht : |t| ≤ 1)
    (hd : F.CoversField (((box n).card : ℝ) • g) (box (n*s)))
    (hc : ∀ (D : Finset Site) (x : Site),
      Price.mean D (F.site f) (Price.envelope 1
        (Price.probe D (patch s (F.site (((box n).card : ℝ) • g)) x))) ≤ C) :
    F.mass (affine f g t) ≤ C * F.mass f := by
  obtain ⟨E,he⟩ := F.covers_compact hf.compact
  have hw := Expansion.compact hf hg t
  obtain ⟨A,ha⟩ := F.covers_compact hw.compact
  refine le_of_tendsto_of_tendsto (Frame.free_tendsto hν (Frame.covered_weight hρ hw)
    (ha.weight_support hρ hw.integrable)) ((Frame.mass_tendsto hν hρ hf).const_mul C) ?_
  filter_upwards [eventually_subset_box E,eventually_subset_box (box (n*s))] with k hk hk'
  refine combine hn ht hρ hf hg (he.mono hk) (fun x => Price.probe_bounded ..) ?_ (hc (box k))
  intro σ
  rw [split hs (hd.site_support hρ),← (hd.mono hk').probe hρ (hg.integrable.smul _),
    Deformation.field_scale,Pi.smul_apply,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Local
end

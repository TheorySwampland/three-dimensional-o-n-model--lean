module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Partner
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# One-leg norm convergence across the deleted band

The estimate needs only an integrable envelope of the smeared two-point
kernel. The ambient field and the intrinsic one-leg realization see
the same norm of the error.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular
open UniqueCFT.Diamond (minkowski)
open UniqueCFT.Entropy.PulseWord.Algebra MeasureTheory Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {D F : Set (Point 2)}
    {K : Point 2 × Point 2 → ℝ} {f : RealTest}

namespace Band

def envelope (K : Point 2 × Point 2 → ℝ) (f : RealTest) (p : Point 2 × Point 2) :=
  K p * |f p.1| * |f p.2|

def Controls (J : JointField 2 E (Fin 2)) (D : Set (Point 2)) (K : Point 2 × Point 2 → ℝ) : Prop :=
  ∀ f, Inside D f → Integrable (envelope K f) ∧
    ‖leg J 0 f‖ ^ 2 ≤ ∫ p, envelope K f p

private theorem bound (hf : Inside D f) (n : ℕ) (p : Point 2 × Point 2) :
    ‖envelope K (lost hf n) p‖ ≤ ‖envelope K f p‖ := by
  have hs (x : Point 2) : |lost hf n x| ≤ |f x| := by
    change |weight n x * f x| ≤ |f x|
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (size n x)
  simp only [envelope, Real.norm_eq_abs, abs_mul, abs_abs]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hs _) (abs_nonneg _))
    (hs _) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem Controls.lost_zero (hk : Controls J D K) (hf : Inside D f) :
    Tendsto (fun n => ‖leg J 0 (lost hf n)‖) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => ∫ p, envelope K (lost hf n) p) atTop (𝓝 0) := by
    have hp : ∀ᵐ p : Point 2 × Point 2, minkowski p.1 p.1 ≠ 0 := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae away
    rw [← integral_zero (α := Point 2 × Point 2) (G := ℝ) (μ := volume)]
    refine tendsto_integral_of_dominated_convergence (fun p => ‖envelope K f p‖)
      (fun n => (hk _ (lost_inside hf n)).1.aestronglyMeasurable) (hk _ hf).1.norm
      (fun n => Eventually.of_forall (bound hf n)) ?_
    filter_upwards [hp] with p h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [vanishes h] with n hn
    have he : lost hf n p.1 = 0 := by
      change weight n p.1 * f p.1 = 0
      rw [hn, zero_mul]
    simp [envelope, he]
  have hs : Tendsto (fun n => ‖leg J 0 (lost hf n)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun n => (hk _ (lost_inside hf n)).2) ht
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

end Band

namespace Sector

open Band

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Sector J D H) {Δ : ℝ} {θ : Conjugation E}

theorem kept_tendsto (hk : Controls J D K) (hf : Inside D f) :
    Tendsto (fun n => S.vector (kept hf n)) atTop (𝓝 (S.vector f)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr ((hk.lost_zero hf).congr' ?_)
  refine Eventually.of_forall fun n => ?_
  change ‖leg J 0 (lost hf n)‖ = dist (S.vector (kept hf n)) (S.vector f)
  rw [dist_comm, ← S.embed.isometry.dist_eq, S.apply _ hf, S.apply _ (kept_inside hf n),
    dist_eq_norm, ← Band.split hf n]
  unfold leg field
  rw [map_sub, map_sub]
  rfl

variable [CompleteSpace H]

/-- Inversion only has to be checked on windows whose closed supports
avoid the null surface. -/
theorem inverts_of_off (hk : Controls J D K)
    (h : ∀ f, Inside D f → (∀ x ∈ tsupport ⇑f, minkowski x x ≠ 0) →
      S.embed (polar S.space (S.vector f)) ∈ closure (Submodule.span ℝ (partners J D F Δ θ) : Set E)) :
    S.Inverts F Δ θ := by
  intro f hf
  refine isClosed_closure.mem_of_tendsto ((S.embed.continuous.tendsto _).comp
    (((polar S.space).continuous.tendsto _).comp (S.kept_tendsto hk hf))) ?_
  exact Eventually.of_forall fun n => h _ (kept_inside hf n) fun _ hx => off hf n hx

end Sector
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end

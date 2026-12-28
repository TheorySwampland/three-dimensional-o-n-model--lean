module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Stage

/-! Uniform free-cube estimates for changing the cutoff at one fixed
mesh. Only the first moment under the original law needs a smallness
estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ}
    {L M D q a B : ℝ}

def scalar (ν : Grid.Law) (p : Part) (b : Bool) (L : ℝ) : Observable :=
  (Grid.Net.plan W ν (Grid.heights N.k N.D) N.k (N.length b) L).scalars
    ν (N.length b) L ((N.k : ℝ)^3) p

def clipping (ν : Grid.Law) (p : Part) (b : Bool) (L : ℝ) : Observable :=
  N.scalar W ν p b L - N.common W ν p b

def clipPrice (k : ℕ) (W : Grid.Window) : ℝ :=
  cubicFactor * (2 * (Grid.Net.bound W k * 4 ^ 24))

theorem clipPrice_nonneg : 0 ≤ clipPrice N.k W :=
  mul_nonneg cubicFactor_nonneg (mul_nonneg zero_le_two
    (mul_nonneg (Grid.Net.bound_pos W N.hk).le (by positivity)))

theorem scalar_control (hν : IsFreeBoundaryState betaChi ν) (p : Part) (b : Bool)
    (hr : N.reach ≤ r) (hL : 1 ≤ L) (hle : L ≤ N.depth b) (hM : N.depth b ≤ 4 * M) :
    Grid.Controlled ν r (Grid.Net.bound W N.k * (N.length b)⁻¹ ^ 3 * (4 * M) ^ 24)
      (N.scalar W ν p b L) := by
  have hs := Grid.Net.scalars_controlled W (Grid.heights N.k N.D)
    hν N.hk (N.length_four b) hL p
  have hp := N.length_pos b
  have hb := Grid.Net.bound_pos W N.hk
  have hR : Grid.Net.reach (N.length b) L ≤ r := by
    apply le_trans _ hr
    rw [← N.reach_eq b]
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left hle (by positivity))
  exact (widen_control hs hR).mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hL) (hle.trans hM) 24) (by positivity))

theorem projected_clip (hν : IsFreeBoundaryState betaChi ν) (p : Part) (b : Bool)
    (hL : 1 ≤ L) :
    project p (internalAverage (N.clipping W ν p b L)) =
      project p (internalAverage (N.scalar W ν p b L)) - N.commonProbe W ν p b := by
  have hx := Grid.Net.scalars_controlled W (Grid.heights N.k N.D)
    hν N.hk (N.length_four b) hL p
  have h := internalAverage_linear hx.bounded (N.common_bounded W hν p b) 1 (-1)
  simp only [one_smul,neg_one_smul,← sub_eq_add_neg] at h
  rw [clipping,commonProbe,scalar,h,project_sub]

theorem clipPrice_le (b : Bool) (hm : 1 ≤ M)
    (hD : clipPrice N.k W ≤ D) (hq : 24 ≤ q) :
    cubicFactor * (2 * (Grid.Net.bound W N.k * (N.length b)⁻¹ ^ 3 * (4 * M) ^ 24)) ≤
      N.intensity b * (D * M ^ q) := by
  have hp := N.length_pos b
  have h₁ : 1 ≤ (N.k : ℝ) := by linarith [N.hk]
  have h₂ : (N.length b)⁻¹ ^ 3 ≤ N.intensity b :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ h₁)
  have h₃ : M ^ 24 ≤ M ^ q := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num; exact hq)
  have h₄ : 0 ≤ M := zero_le_one.trans hm
  have h₅ := N.clipPrice_nonneg W
  refine le_trans ?_ (mul_le_mul h₂ (mul_le_mul hD h₃ (by positivity) (h₅.trans hD))
    (by positivity) (N.intensity_pos b).le)
  rw [clipPrice,mul_pow]
  exact le_of_eq (by ring)

theorem cutoff (hν : IsFreeBoundaryState betaChi ν) (p : Part) (b : Bool)
    (hr : N.reach ≤ r) (hL : 1 ≤ L) (hle : L ≤ N.depth b) (hM : N.depth b ≤ 4 * M)
    (hm : 1 ≤ M) (hD : clipPrice N.k W ≤ D) (hq : 24 ≤ q)
    (hB : projectionFactor * B ≤ D)
    (hs : (∫ σ, |N.clipping W ν p b L σ| ∂ν.toMeasure) ≤
      N.intensity b * (B * M ^ q * Real.exp (-(a * M)))) :
    Cutoff ν r (project p (internalAverage (N.scalar W ν p b L)) - N.commonProbe W ν p b)
      (N.intensity b) a D q M := by
  have hx := N.scalar_control W hν p b hr hL hle hM
  have hy := N.scalar_control W hν p b hr (N.depth_one b) le_rfl hM
  have hc := sub_control hx hy
  have hp := (project_control hν p hc).mono (N.clipPrice_le W b hm hD hq)
  obtain ⟨hi,hb⟩ := hp.lp2 (Or.inr ⟨r,le_rfl,rfl⟩)
  rw [← N.projected_clip W hν p b hL]
  refine ⟨hp.inBox,hi,hb,(project_first hν p hc).trans ?_⟩
  have hm' := zero_le_one.trans hm
  refine (mul_le_mul_of_nonneg_left hs projectionFactor_pos.le).trans ?_
  rw [mul_left_comm projectionFactor,← mul_assoc projectionFactor,← mul_assoc projectionFactor]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (by positivity)) (Real.exp_pos _).le) (N.intensity_pos b).le

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end

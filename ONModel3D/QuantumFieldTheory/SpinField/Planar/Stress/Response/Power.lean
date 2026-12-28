module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts
import UniqueCFT.Analysis.Newton
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! First-window translation in the real component unit. This adapts
the integration by parts of Ising III Lower/Derivative and Lower/Response
to the XY covariance, whose domain is the product of two point spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (axisDerivative_comm compact_axisDerivative
  tsupport_axisDerivative_subset)
open scoped Topology ContDiff

/-- First magnetic point, second magnetic point. -/
abbrev Pair := Point 2 × Point 2

def shift : Pair := (Pi.single 0 1, 0)

def power (Δ : ℝ) (p : Pair) : ℝ := radius (p.1 - p.2) ^ (-2 * Δ)

def pairWindow (f g : RealTest) (p : Pair) : ℝ := f p.1 * g p.2

variable {p : Pair} {Δ : ℝ}

private theorem radius_smooth (h : p.1 ≠ p.2) :
    ContDiffAt ℝ ∞ radius (p.1 - p.2) := by
  have he : ContDiffAt ℝ ∞ (fun q : Point 2 => radius (q - 0)) (p.1 - p.2) :=
    UniqueCFT.contDiffAt_radius_sub (sub_ne_zero.mpr h)
  simpa only [sub_zero] using he

theorem power_smooth (Δ : ℝ) (h : p.1 ≠ p.2) : ContDiffAt ℝ ∞ (power Δ) p :=
  ((radius_smooth h).comp p (contDiffAt_fst.sub contDiffAt_snd)).rpow_const_of_ne
    (p := -2 * Δ) (Geometry.radius_pos (sub_ne_zero.mpr h)).ne'

private theorem radius_shift (h : p.1 ≠ p.2) :
    fderiv ℝ (fun q : Pair => radius (q.1 - q.2)) p shift =
      (p.1 0 - p.2 0) / radius (p.1 - p.2) := by
  have hd := ((radius_smooth h).differentiableAt (by simp)).hasFDerivAt.comp p
    (hasFDerivAt_fst.fun_sub hasFDerivAt_snd)
  change fderiv ℝ (radius ∘ (fun q : Pair => q.1 - q.2)) p shift = _
  rw [hd.fderiv]
  change fderiv ℝ radius (p.1 - p.2) (Pi.single 0 1 - 0) = _
  have he : fderiv ℝ (fun q : Point 2 => radius (q - 0)) (p.1 - p.2) (Pi.single 0 1) =
      ((p.1 - p.2) 0 - (0 : Point 2) 0) / radius ((p.1 - p.2) - 0) :=
    UniqueCFT.partial_radius_sub (sub_ne_zero.mpr h) 0
  simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero] using he

theorem power_shift_pos (hΔ : 0 < Δ) (h : p.1 0 < p.2 0) :
    0 < fderiv ℝ (power Δ) p shift := by
  have hn : p.1 ≠ p.2 := fun he => h.ne (congrFun he 0)
  have hr := Geometry.radius_pos (sub_ne_zero.mpr hn)
  have hq : ContDiffAt ℝ ∞ (fun q : Pair => radius (q.1 - q.2)) p := by
    have ht := (radius_smooth hn).comp p (show ContDiffAt ℝ ∞
      (fun q : Pair => q.1 - q.2) p from contDiffAt_fst.sub contDiffAt_snd)
    exact ht
  have hd := (hq.differentiableAt (by simp)).hasFDerivAt.rpow_const (p := -2 * Δ)
    (Or.inl hr.ne')
  unfold power
  rw [hd.fderiv]
  simp only [smul_apply, smul_eq_mul, radius_shift hn]
  have hp := Real.rpow_pos_of_pos hr (-2 * Δ - 1)
  have ha := div_neg_of_neg_of_pos (sub_neg.mpr h) hr
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (show (-2 : ℝ) < 0 by norm_num) hΔ) hp) ha

theorem pairWindow_smooth (f g : RealTest) : ContDiff ℝ ∞ (pairWindow f g) :=
  ((f.smooth _).comp contDiff_fst).mul ((g.smooth _).comp contDiff_snd)

theorem pairWindow_support (f g : RealTest) :
    tsupport (pairWindow f g) ⊆ tsupport ⇑f ×ˢ tsupport ⇑g := by
  refine closure_minimal ?_ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro p hp
  change f p.1 * g p.2 ≠ 0 at hp
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩

theorem pairWindow_compact {f g : RealTest} (hf : HasCompactSupport ⇑f)
    (hg : HasCompactSupport ⇑g) : HasCompactSupport (pairWindow f g) :=
  (IsCompact.prod hf hg).of_isClosed_subset (isClosed_tsupport _) (pairWindow_support _ _)

theorem pairWindow_shift (f g : RealTest) (p : Pair) :
    fderiv ℝ (pairWindow f g) p shift = axisDerivative 0 f p.1 * g p.2 := by
  have h := (f.differentiableAt.hasFDerivAt.comp p hasFDerivAt_fst).fun_mul
    (g.differentiableAt.hasFDerivAt.comp p hasFDerivAt_snd)
  change fderiv ℝ (fun q : Pair => (⇑f ∘ Prod.fst) q * (⇑g ∘ Prod.snd) q) p shift =
    fderiv ℝ f p.1 (Pi.single 0 1) * g p.2
  rw [h.fderiv]
  simp [shift, mul_comm]

theorem pairVolume : Measure.IsAddHaarMeasure (volume : Measure Pair) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Point 2)) (volume : Measure (Point 2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Dilation.Mixed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Keep the derivative of the outer cutoff explicitly
in the scalar Ward variation. The perturbation is supported
away from this derivative, so its only contribution at the
edge is through the tilted measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Dilation

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile.Insertion (kernel kernel_smooth)
open Equator.Quiet.Profile (gain)
open Equator.Quiet.Profile.Transport.Ward (dilation dilation_value dilation_weight
  scalar variation variation_eq)
variable {L G : Point 2 → ℝ} {c y : Point 2} {h r : ℝ}

def edge (F : Frame) (W L : Point 2 → ℝ) (c y : Point 2) :=
  fderiv ℝ W y (c+y) * gain F.ν F.t (exp (L y))

theorem data (hν : IsFreeBoundaryState betaChi F.ν) (hW : ContDiff ℝ 1 W)
    (hk : HasCompactSupport W) (hl : Continuous L) (c : Point 2) :
    Measurable (edge F W L c) ∧ Integrable (edge F W L c) := by
  have hg : Continuous (fun r => gain F.ν F.t (exp r)) :=
    continuous_iff_continuousAt.mpr fun r => (gain_hasDerivAt_exp hν _ r).continuousAt
  have hc : Continuous (edge F W L c) :=
    ((hW.continuous_fderiv (by simp)).clm_apply (continuous_const.add continuous_id)).mul
      (hg.comp hl)
  refine ⟨hc.measurable,hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hk fun y hy => ?_)⟩
  exact by_contra fun he => hy (by simp [edge,fderiv_of_notMem_tsupport ℝ he])

theorem linear (hρ : 0 < F.ρ) {f d e : Point 2 → ℝ}
    (hw : IsBoundedObservable (F.weight f)) (hd : Integrable d) (he : Integrable e) :
    F.mean f (F.field (d-e)) = F.mean f (F.field d) - F.mean f (F.field e) := by
  have hu : IsBoundedObservable (1 : Observable) := .of_continuous continuous_const
  have h₁ := Density.average hρ hd hw hu
  have h₂ := Density.average hρ he hw hu
  have h₃ := Density.average hρ (hd.sub he) hw hu
  have hh := h₃.value
  simp only [Pi.sub_apply,sub_mul,integral_sub h₁.integrable h₂.integrable,
    ← h₁.value,← h₂.value] at hh
  simpa only [mul_one] using hh

theorem split (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hW : ContDiff ℝ 1 W) (hk : HasCompactSupport W) (hl : ContDiff ℝ 1 L)
    (c : Point 2) :
    scalar F (dilation c) (F.source W L) L =
      value F W L (slope c L) - F.mean (F.source W L) (F.field (edge F W L c)) := by
  have he : Equator.Quiet.Profile.Transport.Ward.variation F (dilation c) (F.source W L) L =
      driveTest F (F.source W L) L (slope c L) - edge F W L c := by
    funext y
    rw [variation_eq hν (hW.differentiable (by simp) y) (hl.differentiable (by simp) y)]
    simp only [dilation_value,dilation_weight,driveTest,Pi.mul_apply,slope,speed,
      edge,Pi.sub_apply,sub_eq_add_neg]
  have hs : Continuous (slope c L) :=
    continuous_const.add (((hl.continuous_fderiv (by simp)).clm_apply
      (continuous_const.add continuous_id)).neg)
  have hc := source_curve hν hW.continuous hk hl.continuous hs
  have hw := (weight_tangent hρ hc).bounded.1
  have hd := (hc.integrated 0).2
  simp only [zero_smul,add_zero] at hw hd
  rw [scalar,he]
  exact linear hρ hw hd (data hν hW hk hl.continuous c).2

theorem fixed (h₀ : ∀ y, fderiv ℝ W y (c+y) ≠ 0 → G y = 0) (F : Frame) (r : ℝ) :
    edge F W (L+r • G) c = edge F W L c := by
  funext y
  by_cases he : fderiv ℝ W y (c+y) = 0
  · simp [edge,he]
  simp [edge,h₀ y he]

end Dilation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive background with a single localized nonnegative perturbation. The perturbation may be tested with either sign inside the real exponential. -/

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

open StatisticalMechanics
open Stress.Fixed
open Expansion (Avoids)

structure Window (F : Frame) {B : ℝ} (P : Pricing F.ν B) (f g : Point 2 → ℝ) (M : ℝ) : Prop where
  smooth : 0 < F.ρ
  base : PositiveSource f B
  direction : PositiveSource g B
  bounded : F.mass f ≤ M
  close : ∃ z, F.CoversField g (move z (box ⌈1*exp F.t⌉₊))
  large : 1 ≤ 1*exp F.t
  ready : P.n ≤ ⌈1*exp F.t⌉₊

def turn (P : Pricing ν B) (M : ℝ) := P.C*M

namespace Window

variable (h : Window F P f g M)
include h

theorem nonneg : 0 ≤ M :=
  zero_le_one.trans ((Frame.mass_one P.free h.smooth h.base.toCompactSource
    h.base.nonneg).trans h.bounded)

theorem blank (r : ℝ) (p : Site) : Window F P (F.blank r p f) (F.blank r p g) M := by
  obtain ⟨z,hz⟩ := h.close
  refine ⟨h.smooth,h.base.blank _ _ _,h.direction.blank _ _ _,?_,⟨z,?_⟩,h.large,h.ready⟩
  · exact (Frame.mass_mono P.free h.smooth (h.base.blank F r p).toCompactSource
      h.base.toCompactSource (h.base.blank F r p).nonneg (Frame.blank_le h.base.nonneg F r p)).trans
      h.bounded
  intro y hy
  refine hz y fun he => hy ?_
  simp [Frame.blank,Frame.removed,he]

theorem envelope {D : Finset Site} (hd : F.CoversField g D)
    (ht : |t| ≤ 1) {w : ℝ → ℝ} (hw : Continuous w) (hw' : ∀ s, |w s| ≤ 1) :
    Price.mean D (F.site f) (fun σ => |exp (t*F.field g σ)*w (F.field g σ)|) ≤ P.C := by
  obtain ⟨z,hz⟩ := h.close
  have he := P.field.window rfl h.smooth ⟨one_pos,le_rfl⟩ h.large h.ready h.base h.direction hz hd
  have hc := Cloud.field_continuous h.smooth h.direction.toCompactSource
  have hb : IsBoundedObservable (fun σ => exp (t*F.field g σ)*w (F.field g σ)) :=
    .of_continuous ((continuous_const.mul hc).rexp.mul (hw.comp hc))
  refine (Price.mean_mono D (F.site f) hb.abs (Price.envelope_bounded he.bounded _) ?_).trans he.bound
  intro σ
  change |exp (t*F.field g σ)*w (F.field g σ)| ≤ _
  rw [abs_mul,abs_exp,Price.envelope]
  refine (mul_le_of_le_one_right (exp_pos _).le (hw' _)).trans (exp_le_exp.mpr ?_)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (ht.trans ((le_div_iff₀ he.range.1).mpr
    (by linarith only [he.range.2]))) (abs_nonneg _)

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end

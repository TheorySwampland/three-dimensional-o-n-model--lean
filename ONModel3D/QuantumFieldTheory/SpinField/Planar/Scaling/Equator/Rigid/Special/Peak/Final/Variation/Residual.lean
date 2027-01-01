module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Marked
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Approximate both residuals on the affine line with the same exponential loss. The degree of this loss does not depend on the order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile (codim)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Series raw Segment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A B C R H K r M : ℝ}
    {F : Frame} {f g u ω b : Point 2 → ℝ} {P : Pricing F.ν B}
    {J : (Point 2 → ℝ) → ℝ → ℝ}

open Equator.Quiet.Profile.Transport
variable {a : Velocity}
open Equator.Quiet.Profile.Price (Hole)
open Source.Lattice (Window)
open Source.Expansion (Posted Mark Family)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {X : ℝ} {w : Window} {q : Hole} {z : Site}

def unmarked (F : Frame) (w : Window) (o : Point 2) (f ω : Point 2 → ℝ) :=
  Ward.scalar F (Ward.dilation o) f ω - Ward.total F w.u w.L f ω

def central (F : Frame) (w : Window) (i : Fin 3) (f ω : Point 2 → ℝ) :=
  Ward.marked F w.u i f ω - 2 * F.moment w.u w.v w.a w.L f ω i

def weighted (F : Frame) (M : ℝ) (f g ω b : Point 2 → ℝ)
    (Y : (Point 2 → ℝ) → (Point 2 → ℝ) → ℝ) (t : ℝ) :=
  Y (affine f g (t/8)) (affine ω b (t/8)) * ratio F M f g (t/8)^2

namespace Bench

variable (h : Bench F P R H A C X M n f g ω b)
include h

theorem unmarkedJet (hr : Arm F P w.u X) (hL : 1 ≤ w.L) (hl : Power X 1 w.L)
    {o : Point 2} (ho : ‖o‖ ≤ R) :
    Jet (n+1) (X^103) (weighted F M f g ω b (unmarked F w o)) := by
  have hp := h.fieldJet hr.ready (dilation h.room ho)
  have ht := h.totalJet hr hL hl
  have hm : Jet (n+1) (X^1) (ratio F M f g) :=
    (Power.const h.large (by norm_num) (by norm_num)).jet (Jet.of_series h.measure)
  have hu := Jet.multiply h.large (Jet.minus h.large hp.narrow.narrow ht) hm.narrow.narrow
  refine (hu.mono (pow_le_pow_right₀ h.radius.one (by decide))).congr fun t _ => ?_
  rw [weighted,unmarked,show t/8 = t/2/2/2 by ring]
  ring

theorem centralJet (hr : Arm F P w.u X) (hs : Arm F P w.v X) (hv : w.v ≤ w.u)
    (hd : 20*w.u ≤ w.a) (hL : 1 ≤ w.L) (hl : Power X 1 w.L) (i : Fin 3) :
    Jet (n+1) (X^103) (weighted F M f g ω b (central F w i)) := by
  have hu := h.markedJet hr i
  have ht := h.momentJet hr hs hv hd hL hl i
  have hk := (Power.const h.large (abs_nonneg 2) (by norm_num)).mul
    (Power.mk h.large ht.nonneg (le_refl (X^101)))
  refine (Jet.minus h.large hu (hk.jet (ht.scale 2))).congr fun t _ => ?_
  rw [weighted,central,show t/8 = t/2/2/2 by ring]
  ring

end Bench

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end

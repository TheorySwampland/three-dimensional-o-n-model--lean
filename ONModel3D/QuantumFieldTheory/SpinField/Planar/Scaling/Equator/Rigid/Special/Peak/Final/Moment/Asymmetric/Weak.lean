module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Remainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common relative error for the initial field and the vacuum
normalization is sufficient. The full charge may be arbitrarily large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

open Moment.Unit (frame pull)
open Source.Tail.Band (Allow)
variable {U T : ℝ}

variable {V : ℝ}

open Gap.Infinity (reduced reduced_bounded pairing_average mean_average shift_scalar)
variable {I O b r : ℝ} {g₀ : Point 2 → ℝ}

open Source.Lattice (siteAt)
open Source.Tail.Band (Guard fits)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero cut_mem)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {f₀ : Point 2 → ℝ} {α β δ₀ η θ : ℝ}

def rate (A J d : ℝ) := (10^12:ℝ)^3*strength A (10*J)*d^(-5/4:ℝ)

structure Weak (F : Frame) (z : Site) (f f₀ : Point 2 → ℝ) (c : Point 2)
    (d J R M σ A C H : ℝ) : Prop extends Core F z f f₀ c d J R M where
  time : 0 ≤ F.t
  free : IsFreeBoundaryState betaChi F.ν
  allow : Allow F.ν M C
  largeCost : 1 ≤ C
  cap : 1 ≤ M
  rich : 1 ≤ A
  decay : Decay σ A c f
  narrow : A ≤ d/J
  valid : H ∈ Ioc (0:ℝ) 1
  weak : C*rate A J d ≤ H
  band : strength A 2 * (unitSize d)^(-5/4:ℝ) ≤ H
  shift : Center.total*(C*A*(d/J)^(-5/4:ℝ)) ≤ H
  match_core : ∀ y, ‖y-c‖ ≤ d/(10*J) → core F c d J f y = f y

namespace Weak

variable (h : Weak F z f f₀ c d J R M σ A C H)
include h

theorem mass : F.mass (core F c d J f) ≤ F.mass f :=
  Frame.mass_mono h.free h.smooth.1 h.base.toCompactSource h.original.toCompactSource
    h.base.nonneg (h.intact.trans h.bounded)

theorem change : |F.mass (core F c d J f)-F.mass f| ≤ H*F.mass f := by
  rw [abs_sub_comm]
  have hm := ratio h.free ⟨h.smooth.1,h.smooth.2.trans (by norm_num)⟩
    h.time h.original h.cap h.decay h.rich h.largeCost h.allow h.offset
    (h.rich.trans h.narrow) h.narrow
  have he := Frame.mass_one h.free h.smooth.1 h.original.toCompactSource h.original.nonneg
  exact hm.trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right h.shift (zero_le_one.trans he)))

theorem light : Light (unitSize d) H f₀ := by
  refine (dilute h.decay h.rich ?_ h.band).mono h.bounded h.scale
  unfold unitSize
  linarith only [h.depth_eq,h.large]

theorem volume_bound (y : Point 2) :
    (unitSize d)^3*remnant F z f f₀ c d J R y ≤ M*rate A J d := by
  have hJ := zero_lt_one.trans_le h.unit
  have hd := zero_lt_one.trans_le h.size
  have ha := zero_lt_one.trans_le h.rich
  have hp : 0 < rate A J d := by unfold rate strength; positivity
  refine le_trans ?_ (le_mul_of_one_le_left hp.le h.cap)
  by_cases hy : remnant F z f f₀ c d J R y = 0
  · rw [hy,mul_zero]; exact hp.le
  have he : d/(10*J) < ‖y-c‖ := by
    by_contra! hx
    exact hy (sub_eq_zero.mpr (le_antisymm
      (((h.first_le.trans h.bounded) y).trans_eq (h.match_core y hx).symm)
      (h.retained y)))
  have hi := volume h.decay h.rich (by positivity : 0 < 10*J) hd (y := y)
    ((div_lt_iff₀' (by positivity : 0 < 10*J)).mp
      (he.trans_le (le_add_of_nonneg_left zero_le_one))).le
  have hv := (sub_le_self (firstField F z (unitSize d) R f₀ y) (h.base.nonneg y)).trans ((h.first_le.trans h.bounded) y)
  rw [unitSize,mul_pow,rate,mul_assoc _ (d^3),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hv (pow_nonneg hd.le _)).trans hi)
    (by positivity)

end Weak

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end

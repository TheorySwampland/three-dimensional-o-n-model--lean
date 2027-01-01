module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Focus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Marks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Preserve the same vacuum comparison for the two bare marks after
both masks are returned to the physical measure. -/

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

variable {Q : ℝ}

open Fee (masked)
open Source.Reference (scalar)

def basic (F : Frame) (z : Site) (a : ℝ) :=
  Gap.pairing F.ν (scalar F a) (shift z (scalar F a))

theorem basic_eq (F : Frame) (z : Site) (ha : 0 < a) :
    a^2 * basic F z a = vacuum F z := by
  rw [basic,scalar,QFTInfra.LatticeMaximalCorrelation.shift_smul,Gap.pairing,vacuum,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun η => ?_)
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  field_simp

theorem Focus.double (h : Focus F z f (F.blank (hole d) 0 f) c (scalar F a)
      d J R M σ A C H P p K W)
    (ho : Observation F d (scalar F a) V)
    (he : Enclosed F (unitSize d) z R (F.blank (hole d) 0 f) (scalar F a) V)
    (hp : Price.Rate U) (hx : Guard F (hole d) (scalar F a) T)
    (hg : ∀ y, ‖y‖ ≤ hole d → core F c d J f y = 0)
    (hv : U*prediction (scalar F a) (index F d) ≤ V) :
    |F.mean f (masked F a d 0 f * masked F a R z f) - basic F z a| ≤
      (C+3)*K*V*H*P*(R/unitSize d)^(-p) := by
  have hu : 0 < hole d := by unfold hole; linarith only [h.large]
  have hr : 0 < hole R := by unfold hole; linarith only [h.remote,h.large]
  have hi : 4*hole d + 4*hole R ≤ dist (F.position 0) (F.position z) := by
    rw [Frame.position_zero,dist_zero_left,h.distance]
    unfold hole
    linarith only [h.remote,h.large]
  have hf : ∀ y, ‖y‖ ≤ hole d → F.blank (hole d) 0 f y = 0 := by
    intro y hy
    rw [Frame.blank,Pi.sub_apply,Frame.removed,Frame.position_zero,sub_zero,cut_one hu hy,
      mul_one,sub_self]
  have hh := h.relative ho he (h.scalar_price hp hx hg hf hv)
  change |Source.Expansion.raw F f _ / F.mass f - _| ≤ _
  rw [masked,masked,shift_zero,Source.Expansion.remove_two h.smooth.1
    h.original.toCompactSource hu hr hi]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Meter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Unit.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A power of the unit is retained in every outer band. The absolute
integral bound for the full field never enters this rescaling. -/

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

def Light (B H : ℝ) (f : Point 2 → ℝ) : Prop :=
  ∀ s ≥ (1:ℝ), ∀ y : Point 2, B*s ≤ ‖y‖ → (B*s)^3*f y ≤ H*s^(-5/4:ℝ)

theorem Light.mono (h : Light B H f) (he : g ≤ f) (hb : 1 ≤ B) : Light B H g :=
  fun s hs y hy => (mul_le_mul_of_nonneg_left (he y)
    (pow_nonneg (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hb hs)) _)).trans (h s hs y hy)

theorem Light.sparse (h : Light B H f) (hh : H ≤ 1) : Unit.Sparse B f := by
  intro s hs y hy
  exact (h s hs y hy).trans (mul_le_of_le_one_left (rpow_nonneg (zero_le_one.trans hs) _) hh)

open Moment.Unit (band weight truncated site covers)

theorem light_band (h : Allow F.ν M C) (ht : 0 ≤ F.t) (hρ : F.ρ ∈ Ioc (0:ℝ) 1)
    (hf : PositiveSource f M) (hH : H ∈ Ioc (0:ℝ) 1) (hm : 1 ≤ M) (hb : 1 ≤ B) (hp : Light B H f)
    (hu : 1 ≤ u) (hv : v ∈ Icc u (2*u))
    {D : Finset Site} (hd : (frame F B).CoversField ((frame F B).band u v 0 (pull F B f)) D) :
    Price.mean D ((frame F B).site ((frame F B).removed u 0 (pull F B f)))
      (fun σ => |(frame F B).weight ((frame F B).band u v 0 (pull F B f)) σ-1|) ≤
      C * H * u^(-5/4:ℝ) := by
  have hB := zero_lt_one.trans_le hb
  have hs := one_le_mul_of_one_le_of_one_le hb hu
  have ha := zero_lt_one.trans_le hs
  have hj := zero_lt_one.trans_le hu
  have hw : B*v ∈ Icc (B*u) (2*(B*u)) :=
    ⟨mul_le_mul_of_nonneg_left hv.1 hB.le,by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hv.2 hB.le⟩
  have hg := hf.band F 0 ha hw.1
  rw [Unit.band hB] at hd
  rw [Unit.band hB,Unit.weight hB,truncated hB,Unit.site hB]
  have hp' := hH.1
  rw [mul_assoc C]
  refine h rfl ht hρ (hf.removed F (B*u) 0) hg.toCompactSource hg.nonneg (B*u) hs _
    ⟨by positivity,(mul_le_of_le_one_left (by positivity) hH.2).trans
      (rpow_le_one_of_one_le_of_nonpos hu (by norm_num))⟩ ?_ 0
    (fun y hy => (Band.placement ha hw _ _ _ y hy).2) D (Unit.covers hB hd)
  intro y
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hm)
  by_cases hy : F.band (B*u) (B*v) 0 f y = 0
  · rw [hy,mul_zero]; positivity
  have hy' := (Band.placement ha hw _ _ _ y hy).1
  rw [Frame.position_zero,dist_zero_right] at hy'
  exact (mul_le_mul_of_nonneg_left (Band.upper hf F 0 _ _ y) (by positivity)).trans (hp _ hu y hy')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end

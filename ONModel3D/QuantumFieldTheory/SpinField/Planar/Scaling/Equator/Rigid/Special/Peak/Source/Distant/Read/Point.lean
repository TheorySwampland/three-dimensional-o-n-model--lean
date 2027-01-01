module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Read.View
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The inner region is centered either at zero or at the sensor.
In the remaining region choose an intermediate length enclosing
both and apply the strict power gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

variable {H M' d m r b k σ : ℝ} {z : Site}

variable {S : Shell F.ν A G} {q p D l U X α e : ℝ} {ω' : Point 2 → ℝ}
open Scale (signal)

variable {R T N n P Z J E V : ℝ}

variable {C φ η : ℝ} {mode : Endpoint.Mode}
open Source.Distant (proximity)
open Scale (thin)

namespace View

variable (v : View F S w M a q p D l b U δ K ρ L m c x ω g ω' t φ N V T Z C z k P)
include v

theorem middle (hg : Test 1 x g) :
    |Endpoint.pair F a w.u w.v z (total F w ω g t) ω' (false,false)| ≤
      C * Scale.inner δ (weak δ ρ) k (proximity F x z) := by
  have hu : 1 ≤ proximity F x z := le_min (v.distance.symm ▸ v.room.magnitude)
    (le_add_of_nonneg_right dist_nonneg)
  have ht := v.setup.large
  rcases le_total (proximity F x z) T with h|h
  · exact v.zone.innermost v.setup.budget v.range hu h _
  have hj : proximity F x z ≤ k := (min_le_left ..).trans_eq v.distance
  have hx : proximity F x z ≤ 2*(1+dist (F.position z) x) :=
    (min_le_right ..).trans (le_mul_of_one_le_left
      (add_nonneg one_pos.le dist_nonneg) one_le_two)
  exact v.zone.away v.setup.budget v.range v.unit hu (ht.trans h) hj rfl
    (v.setup.onset _ h) (v.dose hu hj (by_test hg (ht.trans h) hx))

theorem exterior (hx : 1 ≤ X) (hB : k^δ ≤ B) (hb : B ≤ X*k^δ)
    (hn : N*B ≤ k) (hs : ∀ y, B ≤ ‖y‖ → light g y)
    (hy : ∀ y, dist y (F.position z) ≤ k/10^5 → light g y)
    (mode : Endpoint.Mode) :
    Endpoint.factor F mode z *
      |Endpoint.pair F a w.u w.v z (total F w ω g t) ω' mode| ≤
        C * Scale.outer δ (weak δ ρ) X k := by
  have hc := v.dose v.room.magnitude le_rfl hy
  cases h : mode.2
  · have he := (one_le_rpow v.room.magnitude v.setup.small.1.le).trans hB
    exact v.zone.exterior_scalar hc v.setup.budget v.range v.unit hx h
      (v.room.threshold_le _ fun _ hz => hz.remote) he (v.sparse hB hs)
      v.setup.estimate v.later ((le_div_iff₀ (zero_lt_one.trans_le he)).mpr hn)
      hb v.setup.exponent v.setup.limit
  exact v.zone.exterior_magnetic hc v.setup.budget v.range v.unit hx h

theorem remote (hg : Test 1 x g) (hn : 4*N*depth x ≤ k) :
    |Endpoint.pair F a w.u w.v z (total F w ω g t) ω' (false,false)| ≤
      C * Scale.outer δ (weak δ ρ) (4*depth x) k := by
  have hx : 1 ≤ 4*depth x := by linarith only [depth_one x]
  have ht := one_le_rpow v.room.magnitude v.setup.small.1.le
  let B := max (k^δ) (4*depth x)
  have hB : k^δ ≤ B := le_max_left ..
  have hb : 4*depth x ≤ B := le_max_right ..
  have hp := zero_le_one.trans v.setup.floor
  have h₁ : N*B ≤ k := by
    unfold B
    rw [mul_max_of_nonneg _ _ hp]
    exact max_le v.separation (by linarith only [hn])
  have h₂ : k ≤ 2*(1+dist (F.position z) x) := by
    have he := mul_le_mul_of_nonneg_right v.setup.floor (depth_pos x).le
    have hf := norm_le_norm_sub_add (F.position z) x
    rw [← dist_eq_norm,v.distance] at hf
    unfold depth at he hn
    linarith only [hn,he,hf,norm_nonneg x]
  have h₃ : B ≤ (4*depth x)*k^δ :=
    max_le (le_mul_of_one_le_left (zero_le_one.trans ht) hx)
      (le_mul_of_one_le_right (zero_le_one.trans hx) ht)
  have hh := v.exterior hx hB h₃ h₁ (far_test hg hb) (by_test hg v.room.large h₂) (false,false)
  rwa [show Endpoint.factor F (false,false) z = 1 by rfl,one_mul] at hh

theorem long (hx : depth x*L*depth c ≤ P) (mode : Endpoint.Mode) :
    Endpoint.factor F mode z * |Endpoint.pair F a w.u w.v z (total F w ω g t) ω' mode| ≤
      C * Scale.outer δ (weak δ ρ) 1 k := by
  have he : 4*(depth x*L*depth c)^4 ≤ k^δ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg
      (mul_nonneg (depth_pos x).le (zero_le_one.trans v.data.range.size)) (depth_pos c).le)
      hx 4) (by norm_num : (0:ℝ) ≤ 4)).trans (v.room.size (by decide))
  refine v.exterior le_rfl le_rfl (one_mul _).ge v.separation ?_ ?_ mode
  · intro y hy
    exact wide_light v.data.perturb (by linarith only [hy,he,show 0 ≤ (depth x*L*depth c)^4 by positivity])
  intro y hy
  have hv := near_mark v.distance v.room.positive le_rfl hy
  exact wide_light v.data.perturb (by linarith only [hv,he,v.room.small_le])

end View
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field
end

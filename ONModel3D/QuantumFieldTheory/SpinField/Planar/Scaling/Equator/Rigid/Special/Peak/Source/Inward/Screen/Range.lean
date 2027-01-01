module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Inward.Screen.Target
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the same pointwise screening estimate for both the field
difference and the marked endpoint on each finite band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward.Screen

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)
open Moment.Trial (Envelope Tails schedule)
open Guard (Scope)

variable {F : Frame} {w : Window} {f g ω b : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v B C M q p l H U D E K R η : ℝ}
    {G : Primitive.Control} {Y : Shell F.ν B G} {n : ℕ}

open Source.Expansion (Series)
open Moment.Interpolate (Controlled)
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p₀ : RealTest}
    {O : Set (FieldLaw 2)} {m k N j : ℕ} {W b₀ Z α A : ℝ} {z : Site}

variable (h : WindowData F Y w M a q p C l H U D E K f g ω W Z j x c J)
include h

omit h in
theorem window (h : Scope F Y w M a q p C l H U D E K f g ω)
    (hj : Suitable F 1 c J) (hg : Test 1 x g) (hn : 0 ≤ g)
    (hk : Shelter.Target ν S p₀ O b₀ Z j N) (hν : F.ν = ν)
    (hN : (N:ℝ) ≤ l*exp F.t) (hW : W ∈ Icc 20 (depth x))
    (hO : Shelter.Visit ν S p₀ O F W)
    (hb : (∀ y : Point 2, ‖y‖ ≤ W/4 → b₀ ≤ f y) ∨ (∀ y, dist y x ≤ W/4 → b₀ ≤ f y)) :
    WindowData F Y w M a q p C l H U D E K f g ω W Z j x c J :=
  ⟨h,hj,hW.1,hW.2,hg,fun hr i hz _ ht =>
    (h.active hr hz).screened hk hν hN hg hn ht ⟨by linarith only [hW.1],hW.2⟩ hO hb⟩

theorem weight_bound : ∀ z, |J z| ≤ 1 :=
  h.weight.elim (fun h => h.bound) (fun h z => (h z).trans (min_le_left ..))

theorem one : 1 ≤ W := by linarith only [h.large]

theorem range (hr : U ≤ R) : 1 ≤ R*exp F.t :=
  one_le_mul_of_one_le_of_one_le (h.scope.resources.inner.one.trans hr)
    (one_le_exp (h.scope.packet.depth.trans h.scope.packet.time))

theorem point (hZ : 0 < Z) (hr : U ≤ R) (hz : Trim.useAt F w i R⁻¹ R z)
    (ht : t ∈ Icc (0:ℝ) 1) :
    |(F.pair w.u w.v z (affine f g t) ω-F.pair w.u w.v z f ω)/a^2| ≤
      (Z/W^j)*(R^34)^2 := by
  have hR := h.scope.resources.inner.one.trans hr
  have hp := zero_lt_one.trans_le (one h)
  have ha := h.scope.packet.slice.size
  rw [abs_div,abs_of_pos (sq_pos_of_pos ha),div_le_iff₀ (sq_pos_of_pos ha)]
  exact (h.screen hr i hz _ ht).1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Guard.price_nonneg ..)
      (Guard.radial hR hz.2.1.le) _) (by positivity)) (sq_nonneg _))

theorem marked (hZ : 0 < Z) (hr : U ≤ R) (hz : Trim.useAt F w i R⁻¹ R z)
    (hx : dist (F.position z) x ≤ 1) :
    |cov F f (Source.Cloud.leg F a w.u 0 f ω) (F.point (F.position z))| ≤
      (Z/W^j)*(R^34)^2 := by
  have hR := h.scope.resources.inner.one.trans hr
  have hp := zero_lt_one.trans_le (one h)
  exact ((h.screen hr i hz 0 ⟨le_rfl,zero_le_one⟩).2 (by linarith only [hx])).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Guard.price_nonneg ..)
      (Guard.radial hR hz.2.1.le) _) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward.Screen
end

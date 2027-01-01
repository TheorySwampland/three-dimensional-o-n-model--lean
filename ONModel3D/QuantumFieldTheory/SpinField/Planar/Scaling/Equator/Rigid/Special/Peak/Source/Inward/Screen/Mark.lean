module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Inward.Screen.Range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A test supported far from the origin has only the second
endpoint mark. Its support is contained in the same finite band. -/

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

variable {y : Point 2}

def mark (F : Frame) (a : ℝ) (f ω b : Point 2 → ℝ) (w : Window) (z : Site) :=
  (Source.Insertion.drift F.ν (F.t+ω (F.position z))/a*f (F.position z)*b (F.position z)) *
    cov F f (Source.Cloud.leg F a w.u 0 f ω) (F.point (F.position z))

theorem near (hb : Test 1 x b) (hy : b y ≠ 0) : dist y x ≤ 1 := by
  have hm := hb.localized hy
  rwa [one_smul,Metric.mem_closedBall] at hm

variable (h : WindowData F Y w M a q p C l H U D E K f g ω W Z j x c J)
include h

theorem away (hb : Test 1 x b) : b 0 = 0 := by
  by_contra hn
  have ht := near hb hn
  rw [dist_zero_left] at ht
  have hs := h.size
  unfold depth at hs
  linarith only [h.large,hs,ht]

theorem location (hb : Test 1 x b) (hu : depth x ≤ U) (hz : b (F.position z) ≠ 0) :
    ‖F.position z‖ ∈ Ioc U⁻¹ U := by
  have hd := near hb hz
  have hw := h.size
  have hi := inv_le_one_of_one_le₀ h.scope.resources.inner.one
  unfold depth at hw hu
  have he := abs_norm_sub_norm_le (F.position z) x
  rw [← dist_eq_norm] at he
  obtain ⟨h₁,h₂⟩ := abs_le.mp (he.trans hd)
  exact ⟨by linarith only [h₁,hw,h.large,hi],by linarith only [h₂,hu]⟩

theorem endpoint_eq (hb : Test 1 x b) (hu : depth x ≤ U) (i : Fin 3) :
    Moment.endpoint F w a f ω b J i =
      ∑ z ∈ Trim.belt F w i U⁻¹ U, J z * coefficient F w.a w.L i z * mark F a f ω b w z := by
  classical
  rw [Moment.endpoint,Trim.belt,Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [away h hb,mul_zero,zero_mul,zero_add]
  by_cases he : coefficient F w.a w.L i z = 0
  · simp only [he,mul_zero,zero_mul,ite_self]
  by_cases hz : b (F.position z) = 0
  · simp only [mark,hz,mul_zero,zero_mul,ite_self]
  rw [ite_eq_left (show Trim.useAt F w i U⁻¹ U z from ⟨he,location h hb hu hz⟩)]
  rfl

theorem marked_bound (hZ : 0 < Z) (hB : B ≤ U) (hb : Test 1 x b)
    (hd : ∀ y, dist y x ≤ 1 → |Source.Insertion.drift F.ν (F.t+ω y)/a| ≤ U)
    (hz : Trim.useAt F w i U⁻¹ U z) :
    |mark F a f ω b w z| ≤ U^2 * ((Z/W^j)*(U^34)^2) := by
  have hw := zero_lt_one.trans_le (one h)
  by_cases hx : b (F.position z) = 0
  · rw [mark,hx,mul_zero,zero_mul,abs_zero]
    positivity
  have hp := near hb hx
  have hh := (Trial.source_zero h.scope.data).range (F.position z)
  have hu := zero_lt_one.trans_le h.scope.resources.inner.one
  rw [mark,abs_mul,abs_mul,abs_mul,abs_of_nonneg hh.1]
  refine mul_le_mul ?_ (marked h hZ le_rfl hz hp) (abs_nonneg _) (sq_nonneg _)
  rw [sq]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hh.1) (hb.bounded _)).trans
    (mul_le_mul (hd _ hp) (hh.2.trans hB) hh.1 hu.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward.Screen
end

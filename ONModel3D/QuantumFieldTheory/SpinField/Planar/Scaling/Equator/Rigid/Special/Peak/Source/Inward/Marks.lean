module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Inward.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Endpoint.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Endpoint.Line
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb each scalar drift into a separate site multiplier before
using the estimate with one magnetic endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward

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

open Equator.Quiet.Profile (Count)
open Equator.Quiet.Profile.Insertion (dyadicCost dyadicCost_ge)
open Source.Insertion (cov_comm)

def mark (F : Frame) (a : ℝ) (ω b : Point 2 → ℝ)
    (J : Site → ℝ) (e : Bool) (z : Site) :=
  let y : Point 2 := if e then 0 else F.position z
  J z * (Source.Insertion.drift F.ν (F.t+ω y)/a*b y)

theorem pair_split (F : Frame) (w : Window) (a : ℝ) (f ω b : Point 2 → ℝ)
    (J : Site → ℝ) (i : Fin 3) :
    Moment.endpoint F w a f ω b J i =
      Endpoint.read F w a f ω (mark F a ω b J true) i (true,false) +
      Endpoint.read F w a f ω (mark F a ω b J false) i (false,true) := by
  rw [Moment.endpoint,Endpoint.read,Endpoint.read,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h₁ : Endpoint.pair F a w.u w.v z f ω (true,false) =
      f 0 * cov F f (F.point 0) (Source.Cloud.leg F a w.v z f ω) := by
    simp only [Endpoint.pair,Endpoint.sensor,Source.Expansion.actual,ite_true,
      Bool.false_eq_true,ite_false,Frame.position_zero,Source.Cloud.cov_smul]
  have h₂ : Endpoint.pair F a w.u w.v z f ω (false,true) =
      f (F.position z) * cov F f (Source.Cloud.leg F a w.u 0 f ω) (F.point (F.position z)) := by
    simp only [Endpoint.pair,Endpoint.sensor,Source.Expansion.actual,ite_true,
      Bool.false_eq_true,ite_false]
    rw [cov_comm,Source.Cloud.cov_smul,cov_comm]
  rw [h₁,h₂]
  simp only [mark,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem mark_bound (hu : 1 ≤ U) (hr : U ≤ R) (hs : Short F J R)
    (hb : ∀ y : Point 2, ‖y‖ ≤ 1 → |b y| ≤ 1)
    (hd : ∀ y : Point 2, ‖y‖ ≤ 1 → |Source.Insertion.drift F.ν (F.t+ω y)/a| ≤ U)
    (hj : ∀ z, |J z| ≤ 1) (e : Bool) :
    Short F (mark F a ω b J e) R ∧ ∀ z, |mark F a ω b J e z| ≤ U := by
  refine ⟨fun z hz => hs _ (left_ne_zero_of_mul hz),fun z => ?_⟩
  by_cases hz : J z = 0
  · simpa only [mark,hz,zero_mul,abs_zero] using zero_le_one.trans hu
  have hy : ‖(if e then 0 else F.position z)‖ ≤ 1 := by
    split
    · simp
    exact (hs _ hz).trans (inv_le_one_of_one_le₀ (hu.trans hr))
  rw [mark]
  dsimp only
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (hj z)).trans
    ((mul_le_of_le_one_right (by positivity) (hb _ hy)).trans (hd _ hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward
end

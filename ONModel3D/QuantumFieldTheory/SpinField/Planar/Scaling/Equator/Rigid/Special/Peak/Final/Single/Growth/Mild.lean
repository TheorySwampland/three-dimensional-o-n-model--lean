module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Line.Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use one exponential parameter for the finite number of scalar prices. Constants are absorbed only after the exponent is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p₀ ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}



def Mild (f : ℝ → ℝ) : Prop :=
  ∃ K ≥ (1:ℝ), ∀ᶠ t : ℝ in atTop, |f t| ≤ exp (K*t)

namespace Mild

variable {p q : ℝ → ℝ}

theorem bound (h : Mild p) : ∃ K ≥ (1:ℝ), ∀ᶠ t : ℝ in atTop, p t ≤ exp (K*t) := by
  obtain ⟨K,hK,hk⟩ := h
  exact ⟨K,hK,hk.mono fun t ht => (le_abs_self _).trans ht⟩

theorem fixed (c : ℝ) : Mild (fun _ => c) := by
  refine ⟨1,le_rfl,?_⟩
  simpa only [one_mul] using tendsto_exp_atTop.eventually_ge_atTop |c|

theorem rate (c : ℝ) : Mild (fun t => exp (c*t)) := by
  refine ⟨max 1 c,le_max_left ..,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [abs_exp]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) ht)

theorem basic : Mild exp := by simpa only [one_mul] using rate 1

theorem mag (h : Mild p) : Mild (fun t => |p t|) := by
  simpa only [Mild,abs_abs] using h

theorem mul (h : Mild p) (k : Mild q) : Mild (fun t => p t*q t) := by
  obtain ⟨K,hK,hk⟩ := h
  obtain ⟨L,hL,hl⟩ := k
  refine ⟨K+L,by linarith only [hK,hL],?_⟩
  filter_upwards [hk,hl] with t ht hu
  rw [abs_mul,add_mul,exp_add]
  exact mul_le_mul ht hu (abs_nonneg _) (exp_pos _).le

theorem add (h : Mild p) (k : Mild q) : Mild (fun t => p t+q t) := by
  obtain ⟨K,hK,hk⟩ := h
  obtain ⟨L,hL,hl⟩ := k
  refine ⟨max K L + 1,by linarith only [hK,le_max_left K L],?_⟩
  filter_upwards [hk,hl,tendsto_exp_atTop.eventually_ge_atTop 2,
    eventually_ge_atTop (0:ℝ)] with t ht hu h₂ h₀
  rw [add_mul,one_mul,exp_add]
  refine (abs_add_le ..).trans ?_
  have h₁ := ht.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left K L) h₀))
  have h₃ := hu.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right K L) h₀))
  exact (add_le_add h₁ h₃).trans (by rw [← mul_two]; gcongr)

theorem pow (h : Mild p) (n : ℕ) : Mild (fun t => (p t)^n) := by
  induction n with
  | zero => simpa using fixed 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem max (h : Mild p) (k : Mild q) : Mild (fun t => Max.max (p t) (q t)) := by
  obtain ⟨K,hK,hk⟩ := h.mag.add k.mag
  refine ⟨K,hK,hk.mono fun t ht => ?_⟩
  rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at ht
  change |Max.max (p t) (q t)| ≤ _
  rcases max_choice (p t) (q t) with he|he <;> rw [he] <;>
    linarith only [ht,abs_nonneg (p t),abs_nonneg (q t)]

end Mild

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end

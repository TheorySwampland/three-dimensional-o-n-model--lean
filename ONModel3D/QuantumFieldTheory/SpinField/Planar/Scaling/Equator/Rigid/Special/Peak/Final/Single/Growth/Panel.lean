module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Growth.Budget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the abstract prices to the measured optical parameters. The reference bound and the drift are uniform over the interval of sampled lengths. -/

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

open Equator.Quiet.Profile.Transport
open Source.Representation
open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one cut_zero)
open Source
open Source.Representation.Wall (width δ μ span)
variable {s : Schedule F.ν B} {n m k : ℕ} {E J η : ℝ}
open Pressure (Ratio Small Power)
open Source.Expansion (affine_blank)
variable {θ : ℝ}
open Source.Insertion (drift)
variable {V A₀ σ T : ℝ} {w : Window} {c c' : Point 2}

structure Panel (F : Frame) (w : Window) {B : ℝ} (s : Schedule F.ν B)
    (n m k : ℕ) (a q t C J E K D M L H V U A : ℝ) : Prop where
  control : Control F s n m k a q t w.v w.u C J E K D M L H
  expense : Allow B H U E U A
  large : 1 ≤ E
  radius : 0 < w.f
  scale : 0 ≤ U
  high : U ≤ s.H-1
  counts : ∀ ω : Point 2 → ℝ, |ω 0| ≤ V → Counts F s w.u a D ω
  shift : ∀ r : ℝ, |r| ≤ V → |Source.Insertion.drift F.ν (F.t+r)| ≤ U*a

namespace Panel

variable (p : Panel F w s n m k a q t C J E K D M L H V U A)
include p

theorem calibration {ω' : Point 2 → ℝ} (hω : |ω 0| ≤ V) (hω' : |ω' 0| ≤ V)
    (hd : |ω 0-ω' 0| ≤ d) :
    |F.correction w.u 0 ω - F.correction w.u 0 ω'| ≤ U*a*d := by
  have h₁ := abs_le.mp hω
  have h₂ := abs_le.mp hω'
  let G := fun r : ℝ => codim F.ν (F.t+r)
  have hg (r : ℝ) : HasDerivAt G (Source.Insertion.drift F.ν (F.t+r)) r := by
    have h := (Source.Insertion.codim_hasDerivAt s.P.free (F.t+r)).comp r
      ((hasDerivAt_id' r).const_add F.t)
    simpa only [Function.comp_def,mul_one] using h
  have he := (convex_Icc (-V) V).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hg r).hasDerivWithinAt)
    (fun r hr => (Real.norm_eq_abs _).le.trans (p.shift r (abs_le.mpr hr))) h₂ h₁
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at he
  rw [Frame.correction,Frame.correction,Frame.position_zero,
    show F.count w.u-(3-codim F.ν (F.t+ω 0))-(F.count w.u-(3-codim F.ν (F.t+ω' 0))) =
      G (ω 0)-G (ω' 0) by unfold G; ring]
  exact he.trans (mul_le_mul_of_nonneg_left hd (mul_nonneg p.scale p.control.station.slice.size.le))

theorem local_source (hf : PositiveSource f (B-1))
    (hh : ∀ y, ‖y‖ ≤ 1 → |f y-f 0| ≤ U*‖y‖^(1/2:ℝ)) : Base s f :=
  ⟨hf,fun y hy => (hh y hy).trans (mul_le_mul_of_nonneg_right p.high (by positivity))⟩

theorem positive : 0 ≤ A :=
  (zero_le_one.trans p.control.unit).trans p.expense.left

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Separate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Common resources on the two windows and the estimate for
the centered variation before multiplying by either partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)


namespace Trimmed

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
open Equator.Quiet.Profile.Insertion (CompactSource)
open QFTInfra.Foundation (Point)

variable {F : Frame} {w v : Window} {f f' g ω : Point 2 → ℝ} {J : Site → ℝ}
    {i : Fin 3} {a C K p D : ℝ}
open Source.Expansion (affine)
open Source.Insertion (coefficient)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero)

variable {R E ℓ M H U Z α L q B l e : ℝ} {z : Site} {n j m k : ℕ}
    {c x : Point 2}

open Source.Cloud (leg)
open Source.Insertion (cov)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G}
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {ψ : RealTest}
    {O : Set (FieldLaw 2)} {N : ℕ} {W b t u : ℝ}

open Guard (Scope)
open Moment.Trial (Tails)

variable {mode : Endpoint.Mode}

structure Pair (F : Frame) (Y : Shell F.ν B G) (w : Window)
    (M a q p C l H U D E K ℓ Z : ℝ) (j : ℕ) (f f' g ω : Point 2 → ℝ) : Prop where
  long : Scope F Y w M a q p C l H U D E K f g ω
  short : Scope F Y (shrink w ℓ) M a q p C l H U D E K f' g ω
  radius : 1000 ≤ ℓ
  upper : ℓ ≤ w.L
  large : 4*ℓ ≤ U
  positive : 0 < Z
  support : Screened F w f f' g ℓ Z j

variable (h : Pair F Y w M a q p C l H U D E K ℓ Z j f f' g ω)
include h

theorem unit : 1 ≤ U := h.long.resources.inner.one

theorem length_pos : 0 < ℓ := lt_of_lt_of_le (by norm_num) h.radius

theorem twin (hr : U ≤ R) (hz : Trim.useAt F w i R⁻¹ R z)
    (hd : ‖F.position z‖ ≤ ℓ) :
    Guard.Room F Y (shrink w ℓ) M a q p C l H R f' g ω z := by
  apply h.short.active hr (i := i) (d := R⁻¹)
  refine ⟨?_,hz.2⟩
  change coefficient F w.a ℓ i z ≠ 0
  rw [← common (length_pos h) h.upper hd]
  exact hz.1

theorem vacuous (hr : U ≤ R) (f ω : Point 2 → ℝ) (J : Site → ℝ) (i : Fin 3) :
    reading F (shrink w ℓ) a f ω (Trim.late F R J) i = 0 := by
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : ‖F.position z‖ ≤ R
  · rw [Trim.late,ite_eq_right (not_lt.mpr hz),zero_mul,zero_mul]
  have ht : 4*ℓ ≤ ‖F.position z‖ := h.large.trans (hr.trans (le_of_not_ge hz))
  simp only [shrink,Source.Insertion.coefficient,cut_zero (length_pos h) ht,mul_zero,zero_mul]

theorem tails (α : ℝ) (J : Site → ℝ) (i : Fin 3) :
    Tails F (shrink w ℓ) a f' ω g J i U E α := by
  intro R hr t _
  have hh := h.short.resources.outer.nonneg
  have hp := zero_lt_one.trans_le ((unit h).trans hr)
  rw [vacuous h hr,abs_zero]
  positivity

omit h in
theorem identity (F : Frame) (w : Window) (a : ℝ) (f ω g : Point 2 → ℝ)
    (J : Site → ℝ) (i : Fin 3) (t : ℝ) :
    reading F w a (affine f g t) ω J i - reading F w a f ω J i =
      Trim.integral F w J i (delta F w a f ω g t) := by
  rw [Trim.reading_difference]
  simp only [Trim.integral,delta_eq]

omit h in
theorem inner (s : Scope F Y w M a q p C l H U D E K f g ω)
    (hr : U ≤ R) (ht : t ∈ Icc (0:ℝ) 1) (i : Fin 3) :
    |Trim.integral F w (Trim.early F R⁻¹ 1) i (delta F w a f ω g t)| ≤ U^26*R^(-Y.η) := by
  rw [← identity]
  exact s.short hr (Or.inl (Weight.one F 1 0)) ht i

omit h in
theorem late (s : Scope F Y w M a q p C l H U D E K f g ω)
    (hr : U ≤ R) (ht : t ∈ Icc (0:ℝ) 1) (hs : Tails F w a f ω g 1 i U E α) :
    |Trim.integral F w (Trim.late F R 1) i (delta F w a f ω g t)| ≤ 2*U*R^(-α) := by
  have hh := hs R hr 0 ⟨le_rfl,zero_le_one⟩
  rw [affine,zero_smul,add_zero] at hh
  have he : E ≤ U := by simpa only [pow_one] using s.resources.outer.bound
  have hp := zero_lt_one.trans_le (s.resources.inner.one.trans hr)
  rw [← identity]
  exact (abs_sub ..).trans ((add_le_add (hs _ hr t ht) hh).trans
    (by linarith only [mul_le_mul_of_nonneg_right he (rpow_nonneg hp.le (-α))]))

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end

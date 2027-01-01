module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Inward.Screen.Range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Between the two controlled tails, integrate the physical response
through the finite annulus using the screened pointwise estimate. -/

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

theorem outer (ht : t ∈ Icc (0:ℝ) 1) (hl : Tails F w a f ω g J i U E α)
    (hr : U ≤ R) :
    |reading F w a (affine f g t) ω (Trim.late F R J) i -
      reading F w a f ω (Trim.late F R J) i| ≤ 2*U*R^(-α) := by
  have h₀ := hl R hr 0 ⟨le_rfl,zero_le_one⟩
  rw [affine,zero_smul,add_zero] at h₀
  have he : E ≤ U := by simpa only [pow_one] using h.scope.resources.outer.bound
  have hp := zero_lt_one.trans_le (h.scope.resources.inner.one.trans hr)
  exact (abs_sub ..).trans ((add_le_add (hl _ hr t ht) h₀).trans
    (by linarith only [mul_le_mul_of_nonneg_right he (rpow_nonneg hp.le (-α))]))

theorem variation (hZ : 0 < Z) (ht : t ∈ Icc (0:ℝ) (1/2))
    (hl : Tails F w a f ω g J i U E α) (hr : U ≤ R) :
    |change F w a f ω J i g t| ≤
      27*9^3*R^4*((Z/W^j)*(R^34)^2) + U^26*R^(-Y.η) + 2*U*R^(-α) := by
  have h₁ : t/2 ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 zero_le_two,by linarith only [ht.2]⟩
  have hs := h.scope.short hr h.weight h₁ i
  have he := outer h h₁ hl hr
  have hu := h.scope.resources.inner.one.trans hr
  have hw := zero_lt_one.trans_le (one h)
  rw [change,Trim.reading_difference]
  rw [Trim.reading_difference] at hs he
  exact Trim.bounded (range h hr) ((inv_le_one_of_one_le₀ hu).trans hu) (weight_bound h)
    (by positivity) (fun _ hz => point h hZ hr hz h₁) hs he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward.Screen
end

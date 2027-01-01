module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Inward.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Test the screened comparison against a bounded coefficient on
the first or second marked leg. -/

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

def tested (F : Frame) (w : Window) (a : ℝ) (f ω : Point 2 → ℝ) (J : Site → ℝ)
    (mode : Endpoint.Mode) (z : Site) := J z*single F w a f ω z mode

theorem read_eq (F : Frame) (w : Window) (a : ℝ) (f ω : Point 2 → ℝ) (J : Site → ℝ)
    (i : Fin 3) (mode : Endpoint.Mode) :
    Endpoint.read F w a f ω J i mode =
      Trim.integral F w 1 i (tested F w a f ω J mode) := by
  simp only [Endpoint.read,Trim.integral,tested,single,Pi.one_apply,one_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem early_eq (F : Frame) (w : Window) (a : ℝ) (f ω : Point 2 → ℝ) (J : Site → ℝ)
    (i : Fin 3) (mode : Endpoint.Mode) (R : ℝ) :
    Endpoint.read F w a f ω (Trim.early F R J) i mode =
      Trim.integral F w (Trim.early F R 1) i (tested F w a f ω J mode) := by
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Trim.early,tested,single,Pi.one_apply]
  split <;> ring

theorem late_eq (F : Frame) (w : Window) (a : ℝ) (f ω : Point 2 → ℝ) (J : Site → ℝ)
    (i : Fin 3) (mode : Endpoint.Mode) (R : ℝ) :
    Endpoint.read F w a f ω (Trim.late F R J) i mode =
      Trim.integral F w (Trim.late F R 1) i (tested F w a f ω J mode) := by
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Trim.late,tested,single,Pi.one_apply]
  split <;> ring

theorem early_estimate (h : Scope F Y w M a q p C l H U D E K f g ω)
    (hr : U ≤ R) (hj : ∀ z, |J z| ≤ 1) (he : Endpoint.Active mode) (i : Fin 3) :
    |Trim.integral F w (Trim.early F R⁻¹ 1) i (tested F w a f ω J mode)| ≤
      Inward.amount Y*U^37*R^(-Y.η) := by
  rw [← early_eq]
  refine Inward.marked h hr ?_ ?_ mode he i
  · intro z hz
    by_contra hn
    exact hz (ite_eq_right hn)
  intro z
  unfold Trim.early
  split
  · exact (hj z).trans h.resources.inner.one
  rw [abs_zero]
  exact zero_le_one.trans h.resources.inner.one

theorem compact_late (hr : 4*ℓ ≤ R) (hl : 0 < ℓ)
    (F : Frame) (w : Window) (T : Site → ℝ) (i : Fin 3) :
    Trim.integral F (shrink w ℓ) (Trim.late F R 1) i T = 0 := by
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : ‖F.position z‖ ≤ R
  · rw [Trim.late,ite_eq_right (not_lt.mpr hz),zero_mul,zero_mul]
  have ht := hr.trans (le_of_not_ge hz)
  simp only [shrink,Source.Insertion.coefficient,cut_zero hl ht,mul_zero,zero_mul]

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end

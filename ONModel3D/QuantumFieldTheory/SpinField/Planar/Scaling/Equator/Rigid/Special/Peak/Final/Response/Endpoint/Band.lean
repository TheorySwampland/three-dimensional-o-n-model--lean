module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Endpoint.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Control
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Carry the site multiplier inside the arc for the band estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open Source.Expansion (Family affine Series Line Schedule)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient)

namespace Endpoint

open Source.Tail (Patch)
open Moment.Trial (Run Budget schedule)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Variation (Power)

variable {F : Frame} {a B C H K l r d q x b u v p M t R : ℝ} {z : Site}
    {S : Schedule F.ν B} {f g ω : Point 2 → ℝ} {n : ℕ}
    {G : Primitive.Control} {Y : Shell F.ν B G} {w : Window}
    {J : Site → ℝ} {i : Fin 3} {e : Mode}

open Equator.Quiet.Profile (Count)
open Equator.Quiet.Profile.Insertion (dyadicCost)
open Moment.Trial (Length SourceData Resources)
open Interpolate (Controlled)

variable {U E D α : ℝ}


def arc (F : Frame) (w : Window) (a : ℝ) (f ω g : Point 2 → ℝ)
    (e : Mode) (J : Site → ℝ) (z : Site) (t : ℝ) :=
  J z * curve F w a f ω g e z t

def Tails (F : Frame) (w : Window) (a : ℝ) (f ω g : Point 2 → ℝ)
    (e : Mode) (J : Site → ℝ) (i : Fin 3) (U E α : ℝ) :=
  ∀ R ≥ U, ∀ t ∈ Icc (0:ℝ) 1,
    |read F w a (affine f g t) ω (Trim.late F R J) i e| ≤ E*R^(-α)

theorem total :
    Trim.total F w (fun _ => 1) i (arc F w a f ω g e J) t =
      read F w a (affine f g (t/2)) ω J i e * partition F f g t := by
  rw [Trim.total,read,Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [arc,curve]
  ring

theorem early :
    Trim.total F w (Trim.early F R⁻¹ (fun _ => 1)) i (arc F w a f ω g e J) t =
      read F w a (affine f g (t/2)) ω (Trim.early F R⁻¹ J) i e * partition F f g t := by
  rw [← total]
  apply Finset.sum_congr rfl
  intro z _
  rw [arc,arc,Trim.early,Trim.early]
  split <;> ring

theorem late :
    Trim.total F w (Trim.late F R (fun _ => 1)) i (arc F w a f ω g e J) t =
      read F w a (affine f g (t/2)) ω (Trim.late F R J) i e * partition F f g t := by
  rw [← total]
  apply Finset.sum_congr rfl
  intro z _
  rw [arc,arc,Trim.late,Trim.late]
  split <;> ring

theorem Tails.trim (hl : Tails F w a f ω g e J i U E α)
    (hm : Series (4*K) (partition F f g)) (hr : U ≤ R) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    |Trim.total F w (Trim.late F R (fun _ => 1)) i (arc F w a f ω g e J) t| ≤
      (8*K)*E*R^(-α) := by
  rw [late,abs_mul]
  have hb := hl R hr (t/2) ⟨div_nonneg ht.1 zero_le_two, by linarith only [ht.2]⟩
  exact (mul_le_mul hb (series_bound hm ht) (abs_nonneg _)
    ((abs_nonneg _).trans hb)).trans_eq (by ring)

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end

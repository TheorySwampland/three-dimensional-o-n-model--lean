module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Elapsed.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the four endpoints using additivity, then
write the difference as a unit-time integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Elapsed

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}
variable {n m : ℝ} {K : Set (Point 2)}
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [FirstCountableTopology A]

open Seam (P k B)

variable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hw : 0 < w.f)

def difference (F : Frame) (w : Window) (t s : ℝ) (x : Point 2) :=
  k F w (shiftTime t s x) s x - k F w t s x

theorem subtract {f : ℝ → ℝ} (hf : Continuous f) (d : ℝ) :
    (∫ v in (1:ℝ)..1+d, f v) - (∫ v in (0:ℝ)..0+d, f v) =
      ∫ t in (0:ℝ)..1, f (t+d) - f t := by
  have h (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  have hd : Continuous (fun t => f (t+d)) := hf.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_sub (hd.intervalIntegrable 0 1) (h 0 1),
    intervalIntegral.integral_comp_add_right f]
  linarith only [intervalIntegral.integral_add_adjacent_intervals (h 0 1) (h 1 (1+d)),
    intervalIntegral.integral_add_adjacent_intervals (h 0 (0+d)) (h (0+d) (1+d))]

include hν hρ hA hw

theorem continuous_difference {t s : A → ℝ} {x : A → Point 2}
    (ht : Continuous t) (hs : Continuous s) (hx : Continuous x) (hp : ∀ a, 0 ≤ s a) :
    Continuous (fun a => difference F w (t a) (s a) (x a)) := by
  have hd := ht.add (continuous_duration hs hx hp)
  exact (Scalar.continuous_k hν hρ hA hw hd hs hx hp).sub
    (Scalar.continuous_k hν hρ hA hw ht hs hx hp)

theorem unit (hs : 0 ≤ s) (n : ℝ) (x : Point 2) :
    mask n s x * inner F w 1 s x - mask n s x * inner F w 0 s x =
      ∫ t in Icc (0:ℝ) 1, mask n s x * difference F w t s x := by
  rw [← mul_sub,integral_const_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact congrArg (mask n s x * ·)
    (subtract (continuous_time hν hρ hA hw hs x) (log (D s x)))

theorem regular (hs : 0 < s) (n : ℝ) :
    ContinuousOn (fun t => ∫ x, mask n s x * difference F w t s x) (Icc (0:ℝ) 1) := by
  refine continuousOn_iff_continuous_domRestrict.mpr (integrate n continuous_const hs
    (fun _ => le_rfl) (f := fun t : Icc (0:ℝ) 1 => difference F w t s) ?_)
  intro K hk
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  exact continuous_difference hν hρ hA hw (continuous_subtypeVal.comp continuous_fst)
    continuous_const (continuous_subtypeVal.comp continuous_snd) (fun _ => hs.le)

end Elapsed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

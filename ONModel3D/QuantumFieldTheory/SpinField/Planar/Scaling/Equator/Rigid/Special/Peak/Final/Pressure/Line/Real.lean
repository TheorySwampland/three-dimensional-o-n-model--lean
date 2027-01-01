module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Line.Column
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Real estimates for the scalar numerator and the uniform approximation error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}
open Source.Expansion (Segment)
open Single.Pressure (Small Power)
open Source.Expansion (Leg Posted Family raw Taylor)
open Source.Insertion (mean_sub mean_smul mass_pos)
variable {N : ℝ} {W : Family}
open Source.Expansion (actual corrected counter_le half_mem)
open Source.Representation.Wall (span)
open Single (Station reach fixed singleCost)
variable {s : Schedule F.ν B} {n m k : ℕ} {J E : ℝ}

def mean (F : Frame) (a u : ℝ) (ω f : Point 2 → ℝ) :=
  F.one u 0 f ω / a

def path (F : Frame) (a u : ℝ) (ω f g : Point 2 → ℝ) (t : ℝ) :=
  mean F a u ω (affine f g (t/2))

namespace Column

variable (h : Column F s a l u K f g ω)
include h

theorem ratio_one : ratio F f g 0 = 1 := by
  have hf : 0 < F.mass f := mass_pos (Frame.covered_weight h.ready.smooth h.segment.base)
  simp [ratio,affine,hf.ne']

theorem ratio_bound (ht : |t| ≤ 1/2) : ratio F f g t ∈ Icc 0 (1+K) := by
  have hf : 0 < F.mass f := mass_pos (Frame.covered_weight h.ready.smooth h.segment.base)
  have hg : 0 < F.mass (affine f g (t/2)) := mass_pos (Frame.covered_weight h.ready.smooth
    (Source.Expansion.compact h.segment.base h.segment.direction _))
  refine ⟨mul_nonneg (inv_pos.mpr hf).le hg.le,?_⟩
  rw [ratio,← div_eq_inv_mul,div_le_iff₀ hf]
  exact h.segment.mass _ (half_mem ht)

theorem quotient (W : Family) (t : ℝ) :
    numerator F f g W t =
      F.mean (affine f g (t/2)) (W (affine f g (t/2))) * ratio F f g t := by
  simp only [numerator,ratio,raw_mean h.ready.smooth
    (Source.Expansion.compact h.segment.base h.segment.direction (t/2))]
  ring

theorem equation (t : ℝ) :
    numerator F f g (actual F a u 0 ω) t = path F a u ω f g t * ratio F f g t := by
  rw [h.quotient,path,mean,Source.Expansion.actual,Source.Cloud.leg,mean_smul,Frame.one,← div_eq_inv_mul]

theorem bound (ht : |t| ≤ 1/2) : |path F a u ω f g t| ≤ singleCost s := by
  have hf := h.segment.positive _ (half_mem ht)
  have he := Frame.paid_mean s.P.free h.ready.smooth hf.toCompactSource hf.nonneg
    (h.paid _ (half_mem ht)).1
  rwa [Source.Expansion.actual,Source.Cloud.leg,mean_smul,← div_eq_inv_mul] at he

theorem size (ht : |t| ≤ 1/2) :
    |numerator F f g (actual F a u 0 ω) t| ≤ singleCost s*(1+K) := by
  rw [h.equation,abs_mul,abs_of_nonneg (h.ratio_bound ht).1]
  exact mul_le_mul (h.bound ht) (h.ratio_bound ht).2 (h.ratio_bound ht).1 (Single.single_nonneg s)

theorem error (hr : r ∈ Icc l (reach s.T)) (ht : |t| ≤ 1/2) :
    |numerator F f g (corrected F a (max u r) r 0 ω) t -
      numerator F f g (actual F a u 0 ω) t| ≤ (1+K)*fee s*r^(s.σ/2) := by
  have hf := h.segment.positive _ (half_mem ht)
  obtain ⟨hx,hy⟩ := h.paid _ (half_mem ht)
  have hd := hy _ hr
  have he := Frame.paid_mean s.P.free h.ready.smooth hf.toCompactSource hf.nonneg hd
  have hb := hx.bounded.sub hd.bounded
  rw [sub_sub_cancel] at hb
  rw [mean_sub (Frame.covered_weight h.ready.smooth hf.toCompactSource) hx.bounded hb] at he
  rw [abs_sub_comm,h.quotient,h.quotient,← sub_mul,abs_mul,abs_of_nonneg (h.ratio_bound ht).1]
  exact (mul_le_mul he (h.ratio_bound ht).2 (h.ratio_bound ht).1
    ((abs_nonneg _).trans he)).trans_eq (by ring)

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end

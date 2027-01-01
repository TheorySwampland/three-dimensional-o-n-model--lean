module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Line.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Transfer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Normalized power series for one corrected insertion. -/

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

def numerator (F : Frame) (f g : Point 2 → ℝ) (W : Family) (t : ℝ) :=
  let k := affine f g (t/2)
  (F.mass f)⁻¹ * Source.Expansion.raw F k (W k)

def ratio (F : Frame) (f g : Point 2 → ℝ) (t : ℝ) :=
  (F.mass f)⁻¹ * F.mass (affine f g (t/2))

theorem raw_mean (hρ : 0 < F.ρ) (hf : CompactSource f) (Y : Observable) :
    Source.Expansion.raw F f Y = F.mean f Y * F.mass f :=
  (div_mul_cancel₀ _ (mass_pos (Frame.covered_weight hρ hf)).ne').symm

theorem single_series (h : Segment F f g B ((1+K)*F.mass f)) (hK : 0 ≤ K)
    (hw : Leg F P d z W N) :
    Series (2*(1+K)*N) (numerator F f g W) := by
  have h₀ : 0 < F.mass f := mass_pos (Frame.covered_weight h.smooth h.base)
  obtain ⟨U,V,L,H,c,hu,hv,hl,he⟩ := hw
  have aux {A : Family} {b : ℝ} (ha : Posted F P d z A b) :
      Series (b*((1+K)*F.mass f)+b*((1+K)*F.mass f))
        (fun t => Source.Expansion.raw F (affine f g (t/2)) (A (affine f g (t/2)))) := by
    obtain ⟨_,_,hr,hy⟩ := ha
    exact (hy.single hr h).narrow
  refine (((aux hu).sub (h.factor (aux hv) c (F.position z))).scale (F.mass f)⁻¹).mono ?_
    |>.congr fun t _ => ?_
  · rw [abs_of_pos (inv_pos.mpr h₀)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl
      (show 0 ≤ 2*(1+K) by positivity))
    field_simp
    ring
  have hk := Source.Expansion.compact h.base h.direction (t/2)
  simp only [numerator,he,raw_mean h.smooth hk,mean_sub (Frame.covered_weight h.smooth hk)
    (hu.bounded hk) ((hv.bounded hk).smul _),mean_smul]
  ring

theorem ratio_series (h : Segment F f g B ((1+K)*F.mass f)) (hP : Price.Rate C) :
    Series (2*(1+K)) (ratio F f g) := by
  have h₀ : 0 < F.mass f := mass_pos (Frame.covered_weight h.smooth h.base)
  refine ((h.mass_series hP).narrow.scale (F.mass f)⁻¹).mono ?_
  rw [abs_of_pos (inv_pos.mpr h₀)]
  apply le_of_eq
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end

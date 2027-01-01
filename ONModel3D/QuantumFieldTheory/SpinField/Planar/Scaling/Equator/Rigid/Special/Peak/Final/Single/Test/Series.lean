module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Test.Hole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Divide by the original partition function before estimating the series. All amplification is then charged to the aperture and the smoothing radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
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
open Pressure (Small Power)
open Source.Expansion (affine_blank)
variable {θ : ℝ}

def test (F : Frame) (f g : Point 2 → ℝ) (X : Observable) (t : ℝ) :=
  Source.Expansion.raw F (affine f g t) X / F.mass f

def bare (F : Frame) (u : ℝ) (f g : Point 2 → ℝ) (X : Observable) (t : ℝ) :=
  Source.Expansion.raw F (F.blank u 0 (affine f g t)) (F.A*X) / F.mass f

def marked (F : Frame) (u : ℝ) (f g ω : Point 2 → ℝ) (θ : ℝ) (X : Observable) (t : ℝ) :=
  (1-θ) * bare F u f g X t -
    F.correction u 0 ω * ((f 0+t*g 0) * test F f g (F.point 0 * X) t)

theorem test_series (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hr : Pressure.Ratio F B K) (hf : PositiveSource f B) (hg : Small g) (hx : Power F B I X 2 M) :
    Series (2*(M+K)) (test F f g X) := by
  have hm := zero_lt_one.trans_le (Frame.mass_one hν hρ hf.toCompactSource hf.nonneg)
  have he := (Pressure.simple hν hρ hr hf hg hx).series hρ hf.toCompactSource
    hg.1.toCompactSource hx.bounded
  refine ((he.scale (F.mass f)⁻¹).mono (le_of_eq ?_)).congr
    (fun _ _ => (div_eq_inv_mul ..).symm)
  rw [abs_of_pos (inv_pos.mpr hm)]
  field_simp; ring

theorem bare_series (hρ : 0 < F.ρ)
    (hr : Pressure.Ratio F B K) (hf : PositiveSource f B) (hg : Small g)
    (hx : Power F B I X 2 M) {b : Hole} (hb : Guard F u a L b)
    (hu : 0 < u) (hd : Disjoint I b.guard) (hM : 0 ≤ M) (hk : 0 ≤ K) :
    Series (2*P.A*(L*a)*(M+K)) (bare F u f g X) := by
  have hm := zero_lt_one.trans_le (Frame.mass_one P.free hρ hf.toCompactSource hf.nonneg)
  have ha' := P.wall.pos
  have hf' := hf.blank F u 0
  have hg' := hg.blank F u 0
  have ht := Expansion.avoids hb.fits hu f g
  rw [hb.center] at ht
  have he := (Pressure.guarded P.free hρ hr hf' hg' hx P.wall ht hd).series hρ
    hf'.toCompactSource hg'.1.toCompactSource (b.value_bounded.mul hx.bounded)
  refine ((he.scale (F.mass f)⁻¹).mono ?_).congr ?_
  · rw [abs_of_pos (inv_pos.mpr hm)]
    have hv := Frame.mass_mono P.free hρ hf'.toCompactSource hf.toCompactSource
      hf'.nonneg (Frame.blank_le hf.nonneg _ _ _)
    have hp := b.charge_nonneg
    have he' := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.price ha'.le)
        (add_nonneg hM hk)) two_pos.le
    rw [← div_eq_inv_mul,div_le_iff₀ hm,← two_mul,← mul_assoc]
    refine (mul_le_mul he' hv (zero_le_one.trans (Frame.mass_one P.free hρ hf'.toCompactSource
      hf'.nonneg)) ((by positivity : 0 ≤ 2*(P.A*b.charge*(M+K))).trans he')).trans_eq (by ring)
  intro t _
  rw [bare,hb.value,affine_blank,div_eq_inv_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end

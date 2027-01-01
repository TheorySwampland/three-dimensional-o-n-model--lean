module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Line.Quotient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Test.Marked
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The denominator needs no interpolation. Control it and the real central regularity uniformly over all normalized increments. -/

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

def mass (F : Frame) (f g : Point 2 → ℝ) (d : ℝ) := F.mass (affine f g d) / F.mass f

structure Base (s : Schedule ν B) (f : Point 2 → ℝ) : Prop where
  source : PositiveSource f (B-1)
  regular : ∀ y, ‖y‖ ≤ 1 → |f y-f 0| ≤ (s.H-1)*‖y‖^(1/2:ℝ)

theorem Increment.small (h : Increment g) : Small g := ⟨h.source,h.mass⟩

theorem Base.positive (h : Base s f) : PositiveSource f B :=
  ⟨h.source.toCompactSource,fun y => ⟨(h.source.range y).1,
    (h.source.range y).2.trans (sub_le_self _ one_pos.le)⟩⟩

theorem Base.increment (h : Base s f) (hg : Increment g) (hd : d ∈ Icc (0:ℝ) (1/2)) :
    PositiveSource (affine f g d) B ∧ Regular s (affine f g d) := by
  have hu : d ≤ 1 := by linarith only [hd.2]
  refine ⟨⟨Expansion.compact h.source.toCompactSource hg.source.toCompactSource d,fun y =>
    ⟨add_nonneg (h.source.range y).1 (mul_nonneg hd.1 (hg.source.range y).1),?_⟩⟩,?_⟩
  · change f y + d*g y ≤ B
    linarith only [(h.source.range y).2,(mul_le_of_le_one_left (hg.source.range y).1 hu).trans
      (hg.source.range y).2]
  intro y hy
  rw [show affine f g d y - affine f g d 0 = (f y - f 0) + d*(g y - g 0) by
    simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg hd.1]
  linarith only [h.regular y hy,(mul_le_of_le_one_left (abs_nonneg _) hu).trans (hg.regular y hy)]

theorem quotient (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hr : Pressure.Ratio F B K) (hf : PositiveSource f B) (hg : Increment g) :
    Quotient (mass F f g) (4*(2*(1+K))) := by
  have hh := zero_lt_one.trans_le (Frame.mass_one hν hρ hf.toCompactSource hf.nonneg)
  have ht : Series (2*(1+K)) (mass F f g) := by
    refine (test_series hν hρ hr hf hg.small (Power.one F B 2)).congr fun r _ => ?_
    simp only [test,mass,Expansion.raw,Pi.one_apply,one_mul,Frame.mass]
  have hj : mass F f g 0 = 1 := by
    rw [mass,affine,zero_smul,add_zero,div_self hh.ne']
  refine ⟨hj,fun v hv => ?_,fun v hv => by simpa only [hj] using series_zero ht hv,
    mul_nonneg (by norm_num) ht.nonneg⟩
  rw [mass,le_div_iff₀ hh,one_mul]
  exact Frame.mass_mono hν hρ hf.toCompactSource
    (Expansion.compact hf.toCompactSource hg.source.toCompactSource v) hf.nonneg
    (le_add_of_nonneg_right (smul_nonneg hv.1 hg.source.nonneg))

theorem Transfer.scale (h : Transfer 1 M L) (hp : 0 < a) : Transfer a (a*M) L := by
  intro X D hd hs he r hr
  have hi : Series M (fun v => a⁻¹*X v) :=
    (hs.scale _).mono (by rw [abs_of_pos (inv_pos.mpr hp),inv_mul_cancel_left₀ hp.ne'])
  have hh := h ((one_le_div hp).mpr hd) hi (fun v hv => by
    rw [← div_eq_inv_mul,abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (he v hv) hp.le) r hr
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul,div_le_iff₀ hp] at hh
  exact hh.trans_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end

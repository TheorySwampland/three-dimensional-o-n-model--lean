module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Line.Control
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform continuity at the initial end of a positive increment. The interval for the interpolation is independent of the increment itself. -/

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

def Counts (F : Frame) (s : Schedule F.ν B) (u a D : ℝ) (ω : Point 2 → ℝ) :=
  |F.correction 1 0 ω / a| ≤ s.D ∧ |F.correction u 0 ω| ≤ D*a

theorem increment_pos (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : Base s f) (hg : Increment g) (hd : d ∈ Icc (0:ℝ) (1/2)) :
    0 < F.mass (affine f g d) :=
  zero_lt_one.trans_le (Frame.mass_one hν hρ (hf.increment hg hd).1.toCompactSource
    (hf.increment hg hd).1.nonneg)

namespace Control

variable (h : Control F s n m k a q t l u C J E K D M L H)
include h

theorem point_change (hf : Base s f) (hg : Increment g) (x : Point 2)
    (hd : d ∈ Icc (0:ℝ) (1/4)) :
    |F.mean (affine f g d) (F.point x) - F.mean f (F.point x)| ≤ H*H*d := by
  have hs := h.station
  have hx := (test_series s.P.free hs.ready.smooth h.ratio hf.positive hg.small
    (h.power_two x)).mono h.cost
  have he := (quotient s.P.free hs.ready.smooth h.ratio hf.positive hg).estimate
    h.transfer zero_le_one h.unit
    (fun v hv => test_eq (increment_pos s.P.free hs.ready.smooth hf hg hv) (F.point x))
    hx (fun v hv => h.point (hf.increment hg hv).1 x) hd
  rw [show affine f g 0 = f by simp [affine]] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h.expense (zero_le_one.trans h.unit)) hd.1)

theorem read_change (hf : Base s f) (hg : Increment g) (hx : IsBoundedObservable X)
    (hy : Series (a*M) (marked F u f g ω θ X)) (hw : 1 ≤ U)
    (hb : ∀ w, PositiveSource w B → Regular s w → |read F u w ω θ X| ≤ H*a*U)
    (hd : d ∈ Icc (0:ℝ) (1/4)) :
    |read F u (affine f g d) ω θ X - read F u f ω θ X| ≤ H*(H*a*U)*d := by
  have hs := h.station
  have ha := hs.slice.size
  have hh : a ≤ H*a*U := (le_mul_of_one_le_left ha.le h.unit).trans
    (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans h.unit) ha.le) hw)
  have he := (quotient s.P.free hs.ready.smooth h.ratio hf.positive hg).estimate
    (Transfer.scale h.transfer ha) ha.le hh
    (fun v hv => marked_eq hs.ready.smooth hs.scalar hf.source.toCompactSource
      hg.source.toCompactSource hx (increment_pos s.P.free hs.ready.smooth hf hg hv) ω u θ)
    hy (fun v hv => hb _ (hf.increment hg hv).1 (hf.increment hg hv).2) hd
  rw [show affine f g 0 = f by simp [affine]] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h.expense (ha.le.trans hh)) hd.1)

theorem one_change (hf : Base s f) (hg : Increment g) (hc : Counts F s u a D ω)
    (hd : d ∈ Icc (0:ℝ) (1/4)) :
    |F.one u 0 (affine f g d) ω - F.one u 0 f ω| ≤ H*(H*a)*d := by
  have hx := (Power.one F B 2).mono h.power
  have hy := h.power_two 0
  have hy' : Power F B (cell F 0) (F.point 0*1) 2 (rough C F.ρ) := by rwa [mul_one]
  have hh := h.marked_bound hf hg hx hy' (by norm_num : (0:ℝ) ∈ Icc 0 1) (by simp) hc.2
  have he := h.read_change hf hg hx.bounded hh le_rfl (by
    intro w hw hv
    rw [left_eq,mul_one]
    exact (h.station.mean hw hv hc.1).trans (mul_le_mul_of_nonneg_right h.left
      h.station.slice.size.le)) hd
  simpa only [left_eq,mul_one] using he

theorem joint_change (hf : Base s f) (hg : Increment g) (hc : Counts F s u a D ω)
    (hx : x ≠ 0) (hd : d ∈ Icc (0:ℝ) (1/4)) :
    |read F u (affine f g d) ω (cut u x) (F.point x) -
      read F u f ω (cut u x) (F.point x)| ≤ H*(H*a*weight u x)*d := by
  have ht := h.power_two x
  have hs := h.station
  have hw := weight_one hs.pos x
  have hh := h.marked_bound hf hg ht (h.power_pair x) (cut_mem u x)
    (fun b hb hn => hb.disjoint _ (le_of_not_ge fun he => hn (cut_one hs.pos he))) hc.2
  exact h.read_change hf hg ht.bounded hh hw (fun w hf hr =>
    (hs.read_bound hf hr hc.1 hc.2 hx).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.joint hs.slice.size.le)
        (zero_le_one.trans hw))) hd

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end

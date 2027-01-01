module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Real.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Point.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix the two radii on a physical visit. The same separated test applies at the reference radius and at the radius chosen by a closer sensor. -/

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

def reach (T : Rate ν) := μ T*(span T/2)
def fixed (T : Rate ν) := δ*(span T/2)

theorem reach_pos (T : Rate ν) : 0 < reach T := mul_pos (Wall.μ_mem T).1 (half_pos (Wall.span_pos T))

theorem fixed_pos (T : Rate ν) : 0 < fixed T := mul_pos Wall.δ_mem.1 (half_pos (Wall.span_pos T))

theorem reach_le (T : Rate ν) : reach T ≤ fixed T :=
  mul_le_mul_of_nonneg_right (Wall.μ_mem T).2 (half_pos (Wall.span_pos T)).le

theorem fixed_small (T : Rate ν) : 34*fixed T ≤ 1 := by
  unfold fixed δ
  linarith only [Wall.span_small T]

structure Station (F : Frame) {B : ℝ} (s : Schedule F.ν B) (n m k : ℕ)
    (a q t l u C J E : ℝ) : Prop where
  mesh : Wall.Mesh F s n m l u
  sensor : Points F s.P C
  packing : Shield.Packing J n
  separation : Shield.Separation s.N k
  threshold : (k:ℝ) ≤ F.ρ*exp F.t
  slice : Cloud.Slice F s.C a q t l
  sign : 0 ≤ q
  slow : q ≤ s.σ/2
  holder : s.σ ≤ 1/2
  small : u ≤ reach s.T
  room : 4*l ≤ μ s.T*(u/2)
  factor : l^(-q) ≤ E

def Regular (s : Schedule ν B) (f : Point 2 → ℝ) :=
  ∀ y, ‖y‖ ≤ 1 → |f y-f 0| ≤ s.H*‖y‖^(1/2:ℝ)

theorem regular (hh : Regular s f) (hs : s.σ ≤ 1/2) (hd : 34*d ≤ 1) :
    Cloud.Regular f 0 s.σ s.H d := by
  refine Source.Expansion.weaken (b := d) (α := 1/2) ?_ hs s.holder le_rfl le_rfl hd
  intro y hy
  rw [dist_zero_right] at hy ⊢
  exact hh y (hy.trans hd)

namespace Station

variable (h : Station F s n m k a q t l u C J E)
include h

theorem pos : 0 < u := by linarith only [h.mesh.size,h.mesh.base.smooth]

theorem lower : l ≤ u := by
  have hi := mul_le_of_le_one_left (half_pos h.pos).le (Wall.μ_top s.T).2
  linarith only [hi,h.mesh.cut,h.pos]

theorem thin : 34*u ≤ 1 := by
  linarith only [h.small,reach_le s.T,fixed_small s.T]

theorem room_left : 2*s.P.U*F.ρ ≤ u := h.mesh.sensor.trans h.lower

theorem ready : F.Ready s.P u :=
  h.mesh.base.extend h.lower (by linarith only [h.thin,h.pos])

theorem quarter : q ≤ 1/4 := by linarith only [h.slow,h.holder]

theorem power (hr : l ≤ r) : r^(-q) ≤ E :=
  (rpow_le_rpow_of_nonpos h.mesh.base.positive hr (neg_nonpos.mpr h.sign)).trans h.factor

theorem enlarged : Cloud.Slice F s.C a q t u := by
  have hl := h.lower
  exact ⟨fun T => (h.slice.chain T).slice hl le_rfl,h.slice.size,h.slice.power,h.slice.sign,
    h.slice.error,h.slice.scale.trans hl,
    h.slice.small.trans (pow_le_pow_left₀ h.mesh.base.positive.le hl 2)⟩

theorem count (hη : 0 < η) (hs : q ≤ η) (hE : u^(-η) ≤ E)
    (hc : |F.correction 1 0 ω/a| ≤ s.D) :
    |F.correction u 0 ω| ≤ |Frame.countUnit s.T s.C s.D η 1| *a*E := by
  have ha := h.slice.size
  rw [abs_div,abs_of_pos ha,div_le_iff₀ ha] at hc
  have hu : u ∈ Ioc (0:ℝ) 1 := ⟨h.pos,by linarith only [h.thin]⟩
  have hv := ((h.slice.chain s.T).count_bound hu ⟨one_pos,le_rfl⟩
    (by simpa using h.lower) hη hs ((exp_le_exp.mpr
      (by linarith only [h.slice.sign] : -t ≤ -(t/8))).trans h.slice.error) hc).le
  rw [one_mul] at hv
  exact hv.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) ha.le)
    hE (rpow_nonneg h.pos.le _) (by positivity))

end Station

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end

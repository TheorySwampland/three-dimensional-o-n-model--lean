module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Real.Read
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The separated, intermediate and overlapping sensor regimes give one joint upper bound valid at every nonzero physical point. -/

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

def fee (s : Schedule ν B) (C J E D : ℝ) :=
  |farCost s C| + 64*|restored s C J E| + 64*|erased s C J E| +
    D*B*Points.pairCost s.P C s.N

private theorem read_split {α β ζ m : ℝ} (hθ : m ∈ Icc (0:ℝ) 1)
    (he : α = (1-m)*β-ζ) : |α| ≤ |β| + |ζ| := by
  rw [he]
  refine (abs_sub ..).trans (add_le_add ?_ le_rfl)
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hθ.2)]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hθ.1)

namespace Station

variable (h : Station F s n m k a q t l u C J E)
include h

theorem scalar : IsBoundedObservable F.A :=
  (h.slice.chain s.T u ⟨h.lower,by linarith only [h.thin]⟩ u
    ⟨le_rfl,by linarith only [h.pos]⟩).prepared.scalar.bounded

theorem counter (hf : PositiveSource f B) (hc : |F.correction u 0 ω| ≤ D*a)
    (hx : x ≠ 0) :
    |F.correction u 0 ω * f 0 * F.mean f (F.point 0 * F.point x)| ≤
      D*B*Points.pairCost s.P C s.N * a * weight u x := by
  have hp := Points.pair_pos s.P h.sensor.positive s.separate
  have he := h.sensor.pair h.separation h.threshold hf hx
  have ha := h.slice.size
  have hb := s.field
  have hd : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hc) ha
  rw [abs_mul,abs_mul,abs_of_nonneg (hf.range 0).1]
  exact (mul_le_mul (mul_le_mul hc (hf.range 0).2 (hf.range 0).1 (by positivity))
    (he.trans (mul_le_mul_of_nonneg_left (weight_sq h.pos _) hp.le)) (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem read_bound (hf : PositiveSource f B) (hh : Regular s f)
    (hc : |F.correction 1 0 ω/a| ≤ s.D) (hd : |F.correction u 0 ω| ≤ D*a)
    (hx : x ≠ 0) :
    |read F u f ω (cut u x) (F.point x)| ≤ fee s C J E D * a * weight u x := by
  have ha := h.slice.size
  have hw := weight_one h.pos x
  have he := Points.pair_pos s.P h.sensor.positive s.separate
  have hb := s.field
  have ht : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hd) ha
  have hi := read_eq h.ready.smooth h.scalar hf.toCompactSource
    (Source.Insertion.point_bounded h.ready.smooth x) u (cut u x) ω
  have hj := h.counter hf hd hx
  have hp (K : ℝ) (hk : K ≤ fee s C J E D) :
      K*a*weight u x ≤ fee s C J E D * a * weight u x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk ha.le) (zero_le_one.trans hw)
  rcases le_total ‖x‖ u with hy|hy
  · rw [hi,cut_one h.pos hy,sub_self,zero_mul,zero_sub,abs_neg]
    exact hj.trans (hp _ (le_add_of_nonneg_left (by positivity)))
  rcases le_total (span s.T) ‖x‖ with hz|hz
  · have hu : 4*u ≤ ‖x‖ := by
      have hh := h.small.trans (reach_le s.T)
      unfold fixed δ at hh
      linarith only [hh,hz,h.pos]
    rw [read,cut_zero h.pos hu,zero_mul,sub_zero]
    refine (h.pair_fixed hf hh hc hz).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self _) ha.le).trans
        ((le_mul_of_one_le_right (by positivity) hw).trans (hp _ ?_)))
    unfold fee
    exact ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  have hn := h.close hf hh hc ⟨hy,hz⟩
  have hcub := weight_cube h.pos hy hn.1
  have hv {K : ℝ} {Y : Observable}
      (hh : |F.mean f Y| ≤ K*a*‖F.position (siteAt F x)‖^(-(3:ℝ))) :
      |F.mean f Y| ≤ 64*|K| *a*weight u x :=
    hh.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) ha.le)
      hcub (by positivity) (by positivity)).trans_eq (by ring))
  rcases hn.2 with ⟨hf',hm⟩|hm
  · rw [read,cut_zero h.pos hf',zero_mul,sub_zero]
    refine (hv hm).trans (hp _ ?_)
    unfold fee
    exact ((le_add_of_nonneg_left (abs_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  refine (read_split (cut_mem _ _) hi).trans ((add_le_add (hv hm) hj).trans ?_)
  rw [← add_mul,← add_mul]
  exact hp _ (add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl)

end Station

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end

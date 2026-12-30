module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Direction
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The gated lattice sum is the derivative of a spatial moment
with its gate held fixed. On any fixed mesh the gate can then be
removed exactly, recovering the original contracted moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

open NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (cut cut_smooth cut_compact)

def grouped (F : Frame) (w : Window) (c : Point 2) (G f L : Point 2 → ℝ) :=
  ∑ z ∈ box (F.extent w.L), ((exp F.t)^3)⁻¹ *
    (cut w.L (F.position z) * (1 - cut w.a (F.position z)) * G (F.position z) *
      (2 * (c ⬝ᵥ F.position z)) * F.pair w.u w.v z f L)

theorem grouped_one (F : Frame) (w : Window) (c : Point 2) (f L : Point 2 → ℝ) :
    grouped F w c 1 f L = 2 * (c ⬝ᵥ (fun i => F.moment w.u w.v w.a w.L f L i)) := by
  simp only [grouped, Frame.moment, dotProduct, Pi.one_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

variable {F : Frame} {w : Window} {s h : ℝ} {x : Point 2}

theorem gate_eventually (F : Frame) (w : Window) (hs : 0 < s) (L : Point 2 → ℝ)
    (c : Point 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ f L', grouped F w c (movingGate s ε L) f L' =
      2 * (c ⬝ᵥ (fun i => F.moment w.u w.v w.a w.L f L' i)) := by
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ box (F.extent w.L),
      F.position z = 0 ∨ movingGate s ε L (F.position z) = 1 := by
    refine (eventually_all_finset _).mpr fun z _ => ?_
    by_cases hz : F.position z = 0
    · exact .of_forall fun _ => .inl hz
    let r := s * radius (F.position z)^2 / (exp (L 0) * exp (L (F.position z)))
    have hr : 0 < r := div_pos (mul_pos hs (pow_pos (Stress.Geometry.radius_pos hz) _))
      (mul_pos (exp_pos _) (exp_pos _))
    filter_upwards [Ioc_mem_nhdsGT (half_pos hr)] with ε hε
    have hu : 2 ≤ r / ε := (le_div_iff₀ hε.1).mpr (by linarith only [hε.2])
    exact .inr (smoothTransition.one_of_one_le
      (show 1 ≤ r / ε - 1 by linarith only [hu]))
  filter_upwards [he] with ε hε f L'
  rw [← grouped_one]
  refine Finset.sum_congr rfl fun z hz => ?_
  rcases hε z hz with hq | hq
  · simp [hq]
  rw [hq, Pi.one_apply]

def along (t s h : ℝ) (x : Point 2) (u r : ℝ) :=
  lengthLog t s x u + r • direction t s h x u

theorem gate_derivative (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f) (hs : 0 < s) (hh : 0 < h)
    (hp : h ≤ ‖atPoint s x‖) (t ε u : ℝ) :
    HasDerivAt (fun r : ℝ => grouped F w (b t s x) (movingGate s ε (lengthLog t s x u))
      (F.source (cut w.f) (along t s h x u r)) (along t s h x u r))
      (moment F w t s ε h x u) 0 := by
  have hl := (length_smooth t hs.le x u).continuous
  have hv := (direction_smooth t s x u hh hp).continuous
  unfold grouped moment
  refine HasDerivAt.fun_sum fun z _ => ?_
  rw [entry, drive, Insertion.response_eq hν hρ hA (cut_smooth w.f).continuous (cut_compact hf) hl hv]
  exact ((Insertion.pair_derivative hν hρ hA (cut_smooth w.f).continuous (cut_compact hf)
    hl hv w.u w.v z).const_mul (coefficient w t s ε x u (F.position z))).const_mul _

theorem original_derivative (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f) (hs : 0 < s) (hh : 0 < h)
    (hp : h ≤ ‖atPoint s x‖) (t u : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasDerivAt (fun r : ℝ =>
      2 * (b t s x ⬝ᵥ (fun i => F.moment w.u w.v w.a w.L
        (F.source (cut w.f) (along t s h x u r)) (along t s h x u r) i)))
      (moment F w t s ε h x u) 0 := by
  filter_upwards [gate_eventually F w hs (lengthLog t s x u) (b t s x)] with ε he
  exact (gate_derivative hν hρ hA hf hs hh hp t ε u).congr_of_eventuallyEq
    (.of_forall fun r => (he _ _).symm)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end

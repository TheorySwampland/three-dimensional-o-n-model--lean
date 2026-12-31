module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far.Lattice
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far.Bound
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Signal

/-! The exterior prediction, the signed test and the synchronized
determinant use the exact same covariance. Here the base radius is N
and the peak mesh is R = 4N. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant

open Filter PhaseDiagram Synchronous Projection
open QuantumFieldTheory.SpinField Critical Critical.Interaction Planar.Scaling
open NonGaussian (betaChi)
open Thermal.Bond (width)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {N J R r : ℕ → ℕ} {U : ℕ → Reading} {F : ℕ → Frame} {t : ℕ}
    {ρ B c C d A : ℝ}

theorem Signal.denominator {β : ℝ} (h : Signal β F R J B) :
    ∀ᶠ i in atTop, 0 < (F i).H := by
  obtain ⟨a,ha,he⟩ := h.amplitude
  exact he.mono fun _ hi => pos_of_mul_pos_right (ha.trans_le hi) (pow_pos h.base _).le

namespace Far

theorem lower (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f (mesh N J) Q)
    (hρ : 0 < ρ) (hr : ρ < 3)
    (ha : ∀ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop →
      ∃ M > (0:ℝ), Compact.Input ν p (mesh N J) r U ρ M)
    (hs : ∀ᶠ i in atTop, Unit.Scalar (U i))
    (hc : ∀ᶠ i in atTop, E ν (U i) = 0)
    (hp : ∀ᶠ i in atTop, Positive (U i))
    (hY : ∀ i, (F i).Y = window ν hS f (h.pos i))
    (hH : ∀ i, (F i).H = cov ν (U i) (F i).Y) :
    ∃ d > (0:ℝ), ∀ᶠ i in atTop, d * (row ν (N i) (U i)).D (J i) ≤ (F i).H := by
  obtain ⟨b,hb,ht⟩ := overlap hν hS hf hQ h hρ hr ha hs hc hp
  refine ⟨b/2,half_pos hb,?_⟩
  filter_upwards [ht.eventually_const_lt (half_lt_self hb)] with i hi
  have hd : 0 < D ν (U i) (width 1 (mesh N J i)) := by
    refine lt_of_le_of_ne (norm_nonneg _) fun he => ?_
    rw [← he,div_zero] at hi
    exact (half_pos hb).not_ge hi.le
  rw [hH,hY,row_D,← width_mesh N J i]
  exact ((lt_div_iff₀ hd).mp hi).le

theorem signal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (f : RealTest)
    (hJ : Tendsto J atTop atTop) (href : Orbit.Reference (dyadic ν N U) J t B c C)
    (hR : ∀ i, R i = 4 * N i) (hs : ∀ i, 0 < mesh N J i)
    (hY : ∀ i, (F i).Y = window ν hS f (hs i))
    (hd : Line.Detector ν N J U F d A) :
    Signal betaChi F R J B := by
  refine ⟨zero_lt_one.trans href.one_lt,hJ,⟨d*c,mul_pos hd.scale href.pos,
    Line.signal_lower href hJ hd.scale (hd.far.mono fun _ hi => hi.2.2.2.2)⟩,
    ⟨A,hd.cost,?_⟩,.of_forall fun i => ?_,.of_forall fun i => ?_⟩
  · rw [← free_unique hν NonGaussian.Threshold.free_at_chi]
    exact hd.far.mono fun _ hi => hi.2.2.1
  · rw [hY]; exact positive ν hS f (hs i)
  have he : width (2^(J i)) (R i) = width 1 (mesh N J i) := by
    rw [width_mesh,hR,width,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [he,hY]
  exact exterior ν hS f (hs i)

end Far

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant

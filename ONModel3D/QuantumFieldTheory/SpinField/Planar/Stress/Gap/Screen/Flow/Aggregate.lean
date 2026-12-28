module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Isotropy

/-!
# Averaging over subcubes and separating the pairs
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction Construction.Displacement Construction.Displacement.Posterior
open Construction.Displacement.Report (wall)
open StatisticalMechanics (move mem_move)
open QFTInfra.LatticeMaximalCorrelation renaming shift → push

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R r s n : ℕ} {A B C : ℝ}
  {i : Fin 3} {a : Site → ℝ} {x y : Site} {X Y H : Observable}


def piece (r s : ℕ) (i : Fin 3) (a : Site → ℝ) (x : Site) : Observable :=
  wall (3*s) (array s i (cellWeight r a x))

def aggregate (r : ℕ) (F : Site → Observable) : Observable :=
  ∑ x ∈ box (2*r), push x (F x)

theorem piece_local (hs : 0 < s) (r : ℕ) (i : Fin 3) (a : Site → ℝ) (x : Site) :
    Posterior.Local (3*s) (piece r s i a x) :=
  (array_local hs _ _).wall (by positivity)

theorem aggregate_bounded {F : Site → Observable} (hF : ∀ x, IsBoundedObservable (F x))
    (r : ℕ) : IsBoundedObservable (aggregate r F) :=
  Odd.bounded_sum fun x _ => (hF x).translate _

theorem array_continuous (r : ℕ) (i : Fin 3) (a : Site → ℝ) : Continuous (array r i a) := by
  simp_rw [show array r i a =
    fun σ => ∑ x ∈ box r, a x * Current.bond betaChi i x σ from funext (array_apply r i a)]
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul
    StatisticalMechanics.Stiffness.Generator.continuous_current

theorem wall_sum {T : Finset Site} {F : Site → Observable}
    (hF : ∀ x, IsBoundedObservable (F x)) (s : ℕ) :
    wall s (∑ x ∈ T, F x) = ∑ x ∈ T, wall s (F x) := by
  funext σ
  simp only [wall, gibbsAverage, Finset.sum_apply]
  exact integral_finsetSum _ (fun x _ => (hF x).integrable _)

theorem wall_refine (hs : 0 < s) (hr : 3*s ≤ r) (i : Fin 3) (a : Site → ℝ) :
    (↑(box s).card:ℝ) • wall (3*r) (array r i a) =
      wall (3*r) (aggregate r (piece r s i a)) := by
  rw [← wall_coeff, array_refine (by omega : s ≤ r), aggregate,
    wall_sum (F := fun x => push x (array s i (cellWeight r a x))) (fun x => (array_local hs i (cellWeight r a x)).bounded.translate x),
    wall_sum (F := fun x => push x (piece r s i a x)) (fun x => (piece_local hs r i a x).bounded.translate x)]
  exact Finset.sum_congr rfl fun x hx => (push_tower
    (array_local hs i (cellWeight r a x)).bounded hx
    (by omega : 3*s + 2*r ≤ 3*r) (by positivity)).symm

def test (D : ℝ) (Y : Observable) : Observable := fun σ => min 1 (|Y σ| / D)

theorem test_continuous (hY : Continuous Y) (D : ℝ) : Continuous (test D Y) :=
  continuous_const.min (hY.abs.div_const D)

theorem test_nonneg (h : 0 < A) (Y : Observable) (σ : SpinConfiguration 2) :
    0 ≤ test A Y σ := le_min zero_le_one (div_nonneg (abs_nonneg _) h.le)

theorem test_le (D : ℝ) (Y : Observable) (σ : SpinConfiguration 2) :
    test D Y σ ≤ 1 := min_le_left _ _

theorem test_integral (hY : Continuous Y) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D : ℝ) : (∫ σ, test D Y σ ∂μ.toMeasure) ≤ (∫ σ, |Y σ| ∂μ.toMeasure) / D := by
  rw [← integral_div]
  exact integral_mono ((test_continuous hY D).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hY.abs.div_const D).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun _ => min_le_right _ _)

theorem square_tail (hA : 0 < A) (Y : Observable) (σ : SpinConfiguration 2) :
    |Y σ|^2 ≤ A^2 + |Y σ|^2 * test A Y σ := by
  by_cases h : |Y σ| ≤ A
  · exact (pow_le_pow_left₀ (abs_nonneg _) h _).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (test_nonneg hA Y σ)))
  rw [test, min_eq_left ((one_le_div hA).mpr (le_of_not_ge h)), mul_one]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem tail_refine (hs : 0 < s) (hr : 3*s ≤ r) (i : Fin 3) (a : Site → ℝ) (hA : 0 < A) :
    let Y := wall (3*r) (array r i a)
    let F := aggregate r (piece r s i a)
    ((box s).card:ℝ)^2 * (normMoment (3*r) 2 Y - A^2) ≤
      ∫ σ, F σ ^ 2 * test A Y σ ∂(freeCube (3*r)).toMeasure := by
  intro Y F
  have hr' : 0 < r := by omega
  have hX := array_local hr' i a
  have hY : Posterior.Local (3*r) Y := hX.wall (by positivity)
  have hy : Continuous Y := update_continuous (array_continuous _ _ _) _
  have hF : IsBoundedObservable F :=
    aggregate_bounded (fun x => (piece_local hs r i a x).bounded) _
  have hH : IsBoundedObservable (test A Y) := .of_continuous (test_continuous hy _)
  have hl := wall_dependsOn (by positivity) hX.bounded.1 hX.depends
  have hh : DependsOn (test A Y) (cubeWall (3*r) : Set Site) :=
    fun _ _ h => congrArg (fun u : ℝ => min 1 (|u| / A)) (hl h)
  have hi := ((hY.magnitude 2).bounded.mul hH).integrable (freeCube (3*r))
  have h₁ := integral_mono (hY.int_pow (3*r) 2) ((integrable_const (A^2)).add hi)
    (square_tail hA Y)
  rw [integral_add' (integrable_const _) hi, integral_const, probReal_univ, one_smul] at h₁
  have h₂ := power_wall (by decide : 2 ≤ 2*2) (by positivity) hF hH hh (test_nonneg hA Y)
  have h₃ : wall (3*r) F = ((box s).card:ℝ) • Y := (wall_refine hs hr i a).symm
  simp only [power_twice, h₃, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _ ), mul_pow, mul_assoc, integral_const_mul] at h₂
  simp only [sq_abs (F _)] at h₂
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h₁)
    (sq_nonneg ((box s).card:ℝ))).trans h₂


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction Construction.Displacement Construction.Displacement.Posterior
open Construction.Displacement.Report (wall)
open StatisticalMechanics (move mem_move)
open QFTInfra.LatticeMaximalCorrelation renaming shift → push

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R r s n : ℕ} {A B C : ℝ}
  {i : Fin 3} {a : Site → ℝ} {x y : Site} {X Y H : Observable}


def weightedPair (R : ℕ) (X Y H : Observable) :=
  ∫ σ, X σ * Y σ * H σ ∂(freeCube R).toMeasure

theorem weightedPair_sum {F : Site → Observable} (hF : ∀ x, IsBoundedObservable (F x))
    (hH : IsBoundedObservable H) (r R : ℕ) :
    (∫ σ, (aggregate r F σ)^2 * H σ ∂(freeCube R).toMeasure) =
      ∑ x ∈ box (2*r), ∑ y ∈ box (2*r), weightedPair R (push x (F x)) (push y (F y)) H := by
  have hi (x y : Site) :
      Integrable (fun σ => push x (F x) σ * push y (F y) σ * H σ) (freeCube R).toMeasure :=
    (((hF x).translate x).mul ((hF y).translate y) |>.mul hH).integrable _
  simp only [aggregate, Finset.sum_apply, sq, Finset.sum_mul, Finset.mul_sum, weightedPair]
  rw [Finset.sum_comm, integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi y x)]
  exact Finset.sum_congr rfl fun x _ => integral_finsetSum _ (fun y _ => hi y x)

theorem weightedPair_near (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hH : IsBoundedObservable H) (hp : ∀ σ, 0 ≤ H σ)
    (hx : (∫ σ, |X σ|^2 * H σ ∂(freeCube R).toMeasure) ≤ B)
    (hy : (∫ σ, |Y σ|^2 * H σ ∂(freeCube R).toMeasure) ≤ B) :
    weightedPair R X Y H ≤ B := by
  have h₁ := ((hX.mul hX).mul hH).integrable (freeCube R)
  have h₂ := ((hY.mul hY).mul hH).integrable (freeCube R)
  have hi := ((hX.mul hY).mul hH).integrable (freeCube R)
  have ht := integral_mono (hi.const_mul 2) (h₁.add h₂) (fun σ => by
    simp only [Pi.add_apply]
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [sq_nonneg (X σ - Y σ)]) (hp σ))
  rw [integral_const_mul, integral_add' h₁ h₂] at ht
  simp only [sq_abs] at hx hy
  simp only [sq] at hx hy
  unfold weightedPair
  linarith only [ht, hx, hy]

theorem weightedPair_far (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hH : IsBoundedObservable H) (hp : ∀ σ, 0 ≤ H σ) (hu : ∀ σ, H σ ≤ 1) (R : ℕ) :
    weightedPair R X Y H ≤ (∫ σ, |X σ| * |Y σ| ∂(freeCube R).toMeasure) := by
  refine integral_mono (((hX.mul hY).mul hH).integrable (freeCube R))
    ((hX.abs.mul hY.abs).integrable _) (fun σ => ?_)
  rw [← abs_mul]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hp σ)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (hu σ))

def neighbors (r s : ℕ) (x : Site) :=
  (box (2*r)).filter fun y => dist x y ≤ 16 * (↑(3*s : ℕ) : ℝ)

theorem neighbors_card (r s : ℕ) (x : Site) : (neighbors r s x).card ≤ (box (48*s)).card := by
  have hs : neighbors r s x ⊆ move x (box (48*s)) := by
    intro y hy
    have hm := (Finset.mem_filter.mp hy).2
    rw [dist_comm, dist_eq_norm] at hm
    have hb : y-x ∈ box (48*s) := mem_box_norm.mpr (hm.trans_eq (by push_cast; ring))
    simpa using (mem_move x _).mpr hb
  simpa only [move, Finset.card_map] using Finset.card_le_card hs

theorem sum_pairs {F : Site → Observable} (hF : ∀ x, IsBoundedObservable (F x))
    (hH : IsBoundedObservable H) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hn : ∀ x ∈ box (2*r), ∀ y ∈ box (2*r),
      weightedPair (3*r) (push x (F x)) (push y (F y)) H ≤ B)
    (hf : ∀ x ∈ box (2*r), ∀ y ∈ box (2*r), 16 * (↑(3*s:ℕ):ℝ) < dist x y →
      weightedPair (3*r) (push x (F x)) (push y (F y)) H ≤ C) :
    (∫ σ, (aggregate r F σ)^2 * H σ ∂(freeCube (3*r)).toMeasure) ≤
      ((box (2*r)).card:ℝ) *
        (((box (48*s)).card:ℝ) * B + ((box (2*r)).card:ℝ) * C) := by
  rw [weightedPair_sum hF hH, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => ?_
  calc
    _ ≤ ∑ y ∈ box (2*r), ((if dist x y ≤ 16 * (↑(3*s:ℕ):ℝ) then B else 0) + C) := by
      refine Finset.sum_le_sum fun y hy => ?_
      by_cases h : dist x y ≤ 16 * (↑(3*s:ℕ):ℝ)
      · rw [ite_eq_left h]
        exact (hn x hx y hy).trans (le_add_of_nonneg_right hC)
      rw [ite_eq_right h, zero_add]
      exact hf x hx y hy (lt_of_not_ge h)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (neighbors_card r s x)) hB) le_rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end

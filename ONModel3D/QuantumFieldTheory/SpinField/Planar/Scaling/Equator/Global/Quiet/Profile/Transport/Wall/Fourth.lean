module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Integral
import Mathlib.Tactic.FieldSimp

/-! Fourth moments of the retained score on the moving annulus.
The marked scalar costs a second factor in Hölder's inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open scoped Topology

variable {ν : Grid.Law} {α κ A D β P K : ℝ} {k n : ℕ}

open Rigid.Special.WallFilter.Score (assemble assemble_support assemble_bounded assemble_integral
  sum_price full_local)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Response.Root (Scale)
variable {μ : Grid.Law} {h : ℝ} {r : ℕ} {R : Finset Site} {F : Site → Observable}

open Rigid.Special.WallFilter.Score (raw_total total_bound measurable_total totalWeights)
open Response.Root (netPrice displacement measurable_displacement displacement_le)
variable {U : Stokes.Potential}

def momentPrice (W : Grid.Window) (k : ℕ) (K : ℝ) :=
  (k:ℝ)^3 * (10^9*K / 4096 * netPrice W k 4)

theorem momentPrice_pos (W : Grid.Window) (hk : 4 ≤ (k:ℝ)) (hK : 0 < K) :
    0 < momentPrice W k K := by
  have he := Response.Root.netPrice_pos W k 4
  unfold momentPrice
  positivity

private theorem scaled_moment {M : ℝ} {W : Grid.Window} {X : Observable}
    (hn : 0 < n) (hh : 0 < h)
    (hi : MemLp X 4 μ.toMeasure)
    (hb : lpNorm X 4 μ.toMeasure ≤
      (k:ℝ)^3 * (n*h)⁻¹^3 * (10^9*K / 4096 * netPrice W k 4 * M ^ 24)) :
    MemLp ((n:ℝ)^3 • X) 4 μ.toMeasure ∧
      lpNorm ((n:ℝ)^3 • X) 4 μ.toMeasure ≤ momentPrice W k K * h⁻¹^3 * M ^ 24 := by
  refine ⟨hi.const_smul _,?_⟩
  rw [lpNorm_const_smul,show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
    Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^3)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n:ℝ)^3)).trans_eq ?_
  unfold momentPrice
  field_simp

theorem full_moment (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (H : Grid.Marks)
    (hk : 4 ≤ (k:ℝ)) (hs : Scale n A h) (hK : 0 < K)
    (ha : ∀ i j q, q ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ q (U i j) y‖ ≤ K) {x : Site}
    (hx : x ∈ box (3*n)) (hμ : Grid.Input ν (Grid.Net.reach (n*h) (depth A h) + 3*n) μ) :
    let F := shift x (Stokes.full ν W H k n h (depth A h) U x)
    MemLp F 4 μ.toMeasure ∧
      lpNorm F 4 μ.toMeasure ≤ momentPrice W k K * h⁻¹^3 * depth A h ^ 24 := by
  let o := Stress.position (mesh n) x
  have hp := Grid.Net.valid_plan W H hν hk hs.length hs.depth
  have he := displacement_le H hs.positive hs.length
  have hw := total_bound hp hs.spacing hs.depth he hs.small o hK ha
  have hm := measurable_total hp (measurable_displacement H n) h o U
  obtain ⟨hi,hb⟩ := Response.Root.raw_translate_lp (p := 4)
    (V := totalWeights (Grid.Net.plan W ν H k (n*h) (depth A h)) (displacement H n) h o U)
    hν W H hk hs.length hs.depth (by positivity : 0 ≤ 10^9*K) hw hm (by decide) hx hμ
  simp only [Nat.cast_ofNat] at hi hb
  simp only [Stokes.full,raw_total hp hs.spacing hs.depth he hs.small,
    QFTInfra.LatticeMaximalCorrelation.shift_smul]
  exact scaled_moment hs.positive hs.spacing hi hb

def restrict (R : Finset Site) (F : Site → Observable) (x : Site) :=
  if x ∈ R then F x else 0

theorem bounded_restrict (R : Finset Site) (hb : ∀ x, IsBoundedObservable (F x))
    (x : Site) : IsBoundedObservable (restrict R F x) := by
  unfold restrict
  split
  · exact hb x
  exact IsBoundedObservable.of_continuous continuous_zero

theorem local_restrict {s : ℕ} (R : Finset Site)
    (hf : ∀ x, DependsOn (F x) (box s : Set Site)) (x : Site) :
    DependsOn (restrict R F x) (box s : Set Site) := by
  unfold restrict
  split
  · exact hf x
  exact fun _ _ _ => rfl

theorem assemble_moment (R : Finset Site) (hn : 0 < n) (hD : 0 ≤ D)
    (hf : ∀ x ∈ box (3*n), MemLp (shift x (F x)) 4 ν.toMeasure ∧
      lpNorm (shift x (F x)) 4 ν.toMeasure ≤ D) :
    MemLp (assemble n (restrict R F)) 4 ν.toMeasure ∧
      lpNorm (assemble n (restrict R F)) 4 ν.toMeasure ≤ 729 * D := by
  have hu (x) (hx : x ∈ box (3*n)) :
      MemLp (shift x (restrict R F x)) 4 ν.toMeasure ∧
        lpNorm (shift x (restrict R F x)) 4 ν.toMeasure ≤ D := by
    unfold restrict
    split
    · exact hf x hx
    change MemLp (0 : Observable) 4 ν.toMeasure ∧ lpNorm (0 : Observable) 4 ν.toMeasure ≤ D
    exact ⟨MemLp.zero, by simpa only [lpNorm_zero] using hD⟩
  refine ⟨(memLp_finsetSum' _ fun x hx => (hu x hx).1).const_smul _,?_⟩
  rw [Rigid.Special.WallFilter.Score.assemble,lpNorm_const_smul,show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
    Real.norm_of_nonneg (pow_nonneg (mesh n).property.le 3)]
  exact (mul_le_mul_of_nonneg_left
    (lpNorm_sum_le (fun x hx => (hu x hx).1) (by norm_num))
    (pow_nonneg (mesh n).property.le 3)).trans (sum_price hn hD fun x hx => (hu x hx).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end

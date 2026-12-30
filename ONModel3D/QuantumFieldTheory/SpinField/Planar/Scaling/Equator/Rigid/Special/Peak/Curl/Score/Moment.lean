module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedLocal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedShift
import Mathlib.Tactic.FieldSimp

/-! The original transported entry is local on the report box and has a
uniform second moment at any translate still inside the free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Response.Root (Weight raw Bounded netPrice Scale displacement measurable_displacement
  displacement_le)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {P : Grid.Plan} {ν μ : Grid.Law} {A h M K a B D L : ℝ} {k n r : ℕ}
    {V : P.Ω → Weight P.I} {U : Stokes.Potential}

theorem bounded_raw (hp : P.Valid ν M a B D r) (ha : 0 < a) (hB : 1 ≤ B)
    (hM : 1 ≤ M) (hL : 0 ≤ L) (hw : ∀ t, Bounded (P.data t) M L (V t))
    (hm : ∀ n i b, Measurable fun t => V t n i b) (ℓ c : ℝ) :
    IsBoundedObservable (raw ν ℓ M c P.law P.data V) := by
  obtain ⟨C,hC⟩ := hp.bounded
  let R := 2 * (L / 4096 * Grid.factor a B M P.I *
    (1 + Fintype.card (P.I × Fin 2) * Grid.noiseMoment + Fintype.card (P.I × Fin 2) * C ^ 12))
  refine ⟨Response.Root.measurable_raw ν ℓ c _ hp.measurable hm,|c * ℓ⁻¹^3| * R,fun σ => ?_⟩
  rw [raw,abs_mul,← Real.norm_eq_abs (∫ t, _ ∂P.law.toMeasure)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (norm_integral_le_of_norm_le_const (C := R) (.of_forall fun t =>
    Response.Root.centered_bound_of_signal (hp.regular t) (hC t) ha hB hM hL (hw t) σ)).trans_eq ?_
  rw [probReal_univ,mul_one]

theorem full_local (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (H : Grid.Marks)
    (hk : 4 ≤ (k:ℝ)) (hs : Scale n A h) (hK : 0 < K)
    (ha : ∀ i j q, q ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ q (U i j) y‖ ≤ K) (x : Site) :
    let F := Stokes.full ν W H k n h (depth A h) U x
    IsBoundedObservable F ∧ DependsOn F (box (Grid.Net.reach (n*h) (depth A h)) : Set Site) := by
  let o := Stress.position (mesh n) x
  have hp := Grid.Net.valid_plan W H hν hk hs.length hs.depth
  have he := displacement_le H hs.positive hs.length
  have hw := total_bound hp hs.spacing hs.depth he hs.small o hK ha
  have hm := measurable_total hp (measurable_displacement H n) h o U
  have hB : 1 ≤ max 2 (Grid.Net.variancePrice W k) :=
    (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  simp only [Stokes.full,raw_total hp hs.spacing hs.depth he hs.small]
  refine ⟨(bounded_raw hp (Signal.rate_pos _) hB hs.depth (by positivity) hw hm _ _).smul _,
    fun σ τ e => congrArg ((n:ℝ)^3 * ·) ?_⟩
  exact Response.Root.raw_dependsOn hp.regular _ _ _ _ _ e

def momentPrice (W : Grid.Window) (k : ℕ) (K : ℝ) :=
  (k:ℝ)^3 * (10^9*K / 4096 * netPrice W k 2)

theorem momentPrice_pos (W : Grid.Window) (hk : 4 ≤ (k:ℝ)) (hK : 0 < K) :
    0 < momentPrice W k K := by
  have he := Response.Root.netPrice_pos W k 2
  unfold momentPrice
  positivity

private theorem scaled_moment {W : Grid.Window} {X : Observable}
    (hn : 0 < n) (hh : 0 < h)
    (hi : MemLp X 2 μ.toMeasure)
    (hb : lpNorm X 2 μ.toMeasure ≤
      (k:ℝ)^3 * (n*h)⁻¹^3 * (10^9*K / 4096 * netPrice W k 2 * M ^ 24)) :
    MemLp ((n:ℝ)^3 • X) 2 μ.toMeasure ∧
      lpNorm ((n:ℝ)^3 • X) 2 μ.toMeasure ≤ momentPrice W k K * h⁻¹^3 * M ^ 24 := by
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
    MemLp F 2 μ.toMeasure ∧
      lpNorm F 2 μ.toMeasure ≤ momentPrice W k K * h⁻¹^3 * depth A h ^ 24 := by
  let o := Stress.position (mesh n) x
  have hp := Grid.Net.valid_plan W H hν hk hs.length hs.depth
  have he := displacement_le H hs.positive hs.length
  have hw := total_bound hp hs.spacing hs.depth he hs.small o hK ha
  have hm := measurable_total hp (measurable_displacement H n) h o U
  obtain ⟨hi,hb⟩ := Response.Root.raw_translate_lp (p := 2)
    (V := totalWeights (Grid.Net.plan W ν H k (n*h) (depth A h)) (displacement H n) h o U)
    hν W H hk hs.length hs.depth (by positivity : 0 ≤ 10^9*K) hw hm (by decide) hx hμ
  simp only [Nat.cast_ofNat] at hi hb
  simp only [Stokes.full,raw_total hp hs.spacing hs.depth he hs.small,
    QFTInfra.LatticeMaximalCorrelation.shift_smul]
  exact scaled_moment hs.positive hs.spacing hi hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score
end

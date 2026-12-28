module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strict
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact power covariance in a single probe-normalized law, and the
change to a unit coefficient in each real component. The same exponent
is obtained from the axis reading and the original lattice estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open FirstZero.Ball (RealWord)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
  {η Δ C : ℝ}

namespace Growth

theorem first_pair (h : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hC : 0 < C)
    (he : ∀ t : ℝ, 0 < t → line μ t = C * t ^ (-2 * Δ)) (f g : RealTest) :
    let G := fun x : Point 2 × Point 2 => powerKernel Δ x.1 x.2 * f x.1 * g x.2
    Integrable G ∧ windowPair μ 0 f g = C * ∫ x, G x := by
  let G := fun x : Point 2 × Point 2 => powerKernel Δ x.1 x.2 * f x.1 * g x.2
  let F := fun x : Point 2 × Point 2 =>
    2 * Magnetic.kernel μ 2 ![0, 0] ![x.1, x.2] * f x.1 * g x.2
  have hi : Integrable F ∧ pair μ f g = ∫ x, F x := h.represents hν hS hp hμ f g
  have hfg : F =ᵐ[volume] fun x => 2 * C * G x := by
    filter_upwards [ae_ne] with x hx
    unfold F G powerKernel
    rw [radial hν hS hp hμ hx, he _ (radius_pos (sub_ne_zero.mpr hx))]
    ring
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (mul_pos two_pos hC).ne') G).mp
    (hi.1.congr hfg), ?_⟩
  have hv := hi.2.trans (integral_congr_ae hfg)
  rw [pair, integral_const_mul, mul_assoc] at hv
  exact mul_left_cancel₀ two_ne_zero hv

/-- Reweight the law by the reciprocal square root of the axial
amplitude. This also covers noncompact and coinciding windows. -/
theorem unit_covariance (h : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hC : 0 < C)
    (he : ∀ t : ℝ, 0 < t → line μ t = C * t ^ (-2 * Δ)) :
    Stress.UnitCovariance (μ.map fun ω => (Real.sqrt C)⁻¹ • ω) Δ := by
  intro i j f g
  let d := (Real.sqrt C)⁻¹
  have ho := cluster_orthogonal hν hS hμ
  have hm : RealWord (μ.map fun ω => d • ω) ![i, j] ![f, g] =
      d ^ 2 * (if i = j then windowPair μ 0 f g else 0) := by
    rw [RealWord, mixedMoment_map_smul]
    change d ^ 2 * RealWord μ ![i, j] ![f, g] = _
    rw [components ho]
    simp only [RealWord, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      windowPair]
    rfl
  obtain ⟨hi, hv⟩ := h.first_pair hν hS hp hμ hC he f g
  have hf : d ^ 2 * C = 1 := by
    unfold d
    rw [inv_pow, Real.sq_sqrt hC.le, inv_mul_cancel₀ hC.ne']
  rw [hv] at hm
  simp only [RealWord, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hm
  refine ⟨?_, ?_, ?_⟩
  · by_cases hij : i = j
    · simpa only [ite_eq_left hij, powerKernel] using hi
    simp [hij]
  · obtain ⟨a, ha, hl⟩ := hμ
    let X := ![componentTest (N := 2) i f, componentTest (N := 2) j g]
    have hprod := ((Selection.probe_limit_of_tendsto hν hS hp ha hl).2 2 X).1
    simpa only [X, d, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using!
      integrable_map_smul μ d X hprod
  · by_cases hij : i = j
    · rw [ite_eq_left hij, ← mul_assoc, hf, one_mul] at hm
      simpa only [d, ite_eq_left hij, powerKernel] using! hm
    simpa only [d, ite_eq_right hij, integral_zero, mul_zero] using! hm

end Growth

def Reads (σ : Measure ℝ) (μ : FieldLaw 2) : Prop :=
  ∀ r : ℝ, 0 < r → laplace σ r = line μ r

variable {ρ σ : Measure ℝ} [SFinite ρ] {w : ℝ → ℝ} {c r : ℝ}

/-- On the actual critical cluster, equality gives a single amplitude,
the strict dimension bounds, separated two-point values and the full
covariance after changing the deterministic unit. -/
theorem Comparison.magnetic (h : Comparison ρ σ w) (hm : Moment ρ) (hs : Spectrum σ w)
    (hd : Density (profile σ w)) (hc : 0 ≤ c) (hr : 0 < r)
    (he : axis ρ σ w c r = axis ρ σ w c 0)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hg : Growth ν η) (ha : Reads σ μ) :
    let Δ := (3 - axis ρ σ w c 0) / 2
    c = 0 ∧ 1 / 2 + η / 2 ≤ Δ ∧ Δ ≤ 3 / 4 - η / 2 ∧ 0 < line μ 1 ∧
    (∀ i j : Fin 2, ∀ x y : Point 2, x ≠ y →
      Magnetic.kernel μ 2 ![i, j] ![x, y] =
        if i = j then line μ 1 * powerKernel Δ x y else 0) ∧
    Stress.UnitCovariance (μ.map fun ω => (Real.sqrt (line μ 1))⁻¹ • ω) Δ := by
  let d := (3 - axis ρ σ w c 0) / 2
  obtain ⟨hz, _, hpos, hpow⟩ := h.two_point hm hs hd hc hr he
  rw [ha 1 one_pos] at hpos hpow
  have hpw (t : ℝ) (ht : 0 < t) : line μ t = line μ 1 * t ^ (-2 * d) :=
    (ha t ht).symm.trans (hpow t ht)
  have hb := exponent_bounds (hg.strict hν hS hp hμ) (q := 2 * d) fun x hx => by
    rw [hpw x hx, neg_mul]
  refine ⟨hz, ?_, ?_, hpos, ?_, hg.unit_covariance hν hS hp hμ hpos hpw⟩
  · change 1 / 2 + η / 2 ≤ d
    linarith only [hb.1]
  · change d ≤ 3 / 4 - η / 2
    linarith only [hb.2]
  · intro i j x y hxy
    rw [pair_line hν hS hp hμ i j hxy, hpw _ (radius_pos (sub_ne_zero.mpr hxy))]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end

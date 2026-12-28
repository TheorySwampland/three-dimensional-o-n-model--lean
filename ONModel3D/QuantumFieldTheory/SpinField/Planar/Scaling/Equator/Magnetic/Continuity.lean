module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Spatial
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-! A dyadic mesh is only used to compare two choices of lattice
representatives. The original mesh and its field unit are retained. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Stress (position)
open Stress.Fixed.Construction.Magnetic (dyadic_subsequence lift_of_ratio dyadic_rigid)
open NonGaussian.Harmonic.Magnetic (mesh)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    {a : ℕ → Spacing} {z : UnitFn} {n : ℕ} {x x' : ℕ → Fin n → Site} {y : Config 2 n}

/-- No limit law need be fixed to compare the two readings in a probe unit. -/
theorem probe_rigid (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (l : Fin n → Fin 2) (hi : Function.Injective y) (ha : Vanishing a)
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y))
    (hx' : Tendsto (fun k => position (a k) ∘ x' k) atTop (𝓝 y)) :
    Tendsto (fun k => (probeUnit ν S p (a k)).val ^ n * spinMoment ν l (x k) -
      (probeUnit ν S p (a k)).val ^ n * spinMoment ν l (x' k)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  have hau : Vanishing (a ∘ u) := ha.comp hu
  obtain ⟨φ, v, r, hφ, hv, hr, ht⟩ := dyadic_subsequence hau
  have huφ : Tendsto (u ∘ φ) atTop atTop := hu.comp hφ.tendsto_atTop
  have hdy : Function.Injective (fun i => r • y i) := fun i j hij =>
    hi (smul_right_injective _ hr.ne' hij)
  have hl := lift_of_ratio (a := a ∘ (u ∘ φ)) (x := x ∘ (u ∘ φ)) ht (hx.comp huφ)
  have hl' := lift_of_ratio (a := a ∘ (u ∘ φ)) (x := x' ∘ (u ∘ φ)) ht (hx'.comp huφ)
  have hdiff := dyadic_rigid (probe_separated hν hS hp) l hv hdy hl hl'
  obtain ⟨ψ, ρ, hψ, hρ, _⟩ := probe_extract hν hS hp (hau.subseq hφ)
  have hc := ratio hν hS hp ((hau.subseq hφ).subseq hψ) hρ.1
    (b := (mesh ∘ v) ∘ ψ) ((Harmonic.Magnetic.vanishing hv).subseq hψ) hr
    (ht.comp hψ.tendsto_atTop)
  have hm := (hc.pow n).mul (hdiff.comp hψ.tendsto_atTop)
  rw [mul_zero] at hm
  refine ⟨φ ∘ ψ, hm.congr fun k => ?_⟩
  have hne : (probeUnit ν S p (mesh (v (ψ k)))).val ^ n ≠ 0 :=
    pow_ne_zero _ (probeUnit ν S p (mesh (v (ψ k)))).property.ne'
  simp only [Function.comp_apply, div_pow, mul_sub, ← mul_assoc, div_mul_cancel₀ _ hne]

/-- At a distinct configuration a common physical neighborhood works
for every sufficiently fine spacing, independently of any extraction. -/
theorem probe_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (l : Fin n → Fin 2) (hi : Function.Injective y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ b in atBot, ∀ u v : Fin n → Site,
      (∀ i, dist (position b (u i)) (y i) ≤ δ) →
      (∀ i, dist (position b (v i)) (y i) ≤ δ) →
      |(probeUnit ν S p b).val ^ n * spinMoment ν l u -
        (probeUnit ν S p b).val ^ n * spinMoment ν l v| ≤ ε := by
  by_contra hn
  let r (j : ℕ) : Spacing := ⟨1 / (j + 1 : ℝ), one_div_pos.mpr (by positivity)⟩
  have hr : Vanishing r := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb (j : ℕ) : ∃ b : Spacing, b ≤ r j ∧ ∃ u v : Fin n → Site,
      (∀ i, dist (position b (u i)) (y i) ≤ (r j).val) ∧
      (∀ i, dist (position b (v i)) (y i) ≤ (r j).val) ∧
      ε < |(probeUnit ν S p b).val ^ n * spinMoment ν l u -
        (probeUnit ν S p b).val ^ n * spinMoment ν l v| := by
    by_contra! hg
    exact hn ⟨_, (r j).property, eventually_atBot.mpr ⟨r j, hg⟩⟩
  choose b hb u v hu hv hbad using hb
  have hvan : Vanishing b := squeeze_zero (fun j => (b j).property.le) hb hr
  have hnear (w : ℕ → Fin n → Site)
      (hw : ∀ j i, dist (position (b j) (w j i)) (y i) ≤ (r j).val) :
      Tendsto (fun j => position (b j) ∘ w j) atTop (𝓝 y) :=
    tendsto_pi_nhds.mpr fun i => tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun j => hw j i) hr)
  have ht := probe_rigid hν hS hp l hi hvan (hnear u hu) (hnear v hv)
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  rw [Real.dist_eq, sub_zero] at hj
  exact (hbad j).not_ge hj.le

/-- An arbitrary deterministic unit is allowed on a realizing sequence.
Its ratio to a reference probe unit is eventually bounded by the second moment. -/
theorem near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : HasFieldLimit atTop (fun k => law ν S z (a k)) μ)
    (l : Fin n → Fin 2) (hi : Function.Injective y)
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ u : Fin n → Site,
      (∀ i, dist (position (a k) (u i)) (y i) ≤ δ) →
        |(z (a k)).val ^ n * spinMoment ν l u - (z (a k)).val ^ n * spinMoment ν l (x k)| ≤ ε := by
  let C := |(Orbit.deviation plateau μ) ^ n| + 1
  have hC : 0 < C := by unfold C; positivity
  have hbound : ∀ᶠ k in atTop, |((z (a k)).val * probeNorm ν S plateau (a k)) ^ n| ≤ C :=
    ((tendsto_probe_factor hS h plateau).pow n).abs.eventually_le_const (lt_add_one _)
  obtain ⟨δ, hδ, hu⟩ := probe_uniform hν hS plateau_ne_zero l hi (div_pos hε hC)
  have hnear : ∀ᶠ k in atTop, ∀ i, dist (position (a k) (x k i)) (y i) ≤ δ :=
    eventually_all.mpr fun i => (tendsto_iff_dist_tendsto_zero.mp
      (tendsto_pi_nhds.mp hx i)).eventually_le_const hδ
  have ht := Ratio.tendsto_atBot_of_vanishing ha
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [ht.eventually hu, hnear, hbound,
    ht.eventually (probe_pos hν hS plateau_ne_zero)] with k hk hy hb hp u hux
  have hh := (mul_le_mul hb (hk u (x k) hux hy) (abs_nonneg _) hC.le).trans_eq
    (mul_div_cancel₀ ε hC.ne')
  rw [← abs_mul, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_pow] at hh
  simpa only [probeUnit, dite_eq_left hp, mul_inv_cancel_right₀ hp.ne'] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic

module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Distance
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The single-bond estimate and its clipped version in
embedding/association/longitudinal.md, lines 48–64. There are at most six
incident bonds. Splitting each variation adds two copies of the radial term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory ProbabilityTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Hidden (far)
open Longitudinal (clip)

variable {N : ℕ+} {β ε : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x y a : Site} {F : Spin N → ℝ}

def plus (A : Finset (Fin N)) (x y : Site) (σ : SpinConfiguration N) : ℝ :=
  dot A x x σ + (1 - dot A x x σ) * dot A x y σ

def minus (A : Finset (Fin N)) (x y : Site) (σ : SpinConfiguration N) : ℝ :=
  dot A x x σ - dot A x x σ * dot Aᶜ x y σ

theorem continuous_plus (A : Finset (Fin N)) (x y : Site) : Continuous (plus A x y) :=
  (continuous_dot A x x).add
    ((continuous_const.sub (continuous_dot A x x)).mul (continuous_dot A x y))

theorem continuous_minus (A : Finset (Fin N)) (x y : Site) : Continuous (minus A x y) :=
  (continuous_dot A x x).sub ((continuous_dot A x x).mul (continuous_dot Aᶜ x y))

theorem Neighbors.exists_incident (h : Neighbors x y) :
    ∃ e ∈ incidentBonds {x}, far x e = y := by
  obtain ⟨d, h | h⟩ := h
  · exact ⟨(x, d), mem_incident.mpr (Or.inl (Finset.mem_singleton_self _)), by
      simp [far, target, h]⟩
  · have hy : y ≠ x := by
      intro he
      have hk := congrFun (he.trans h) d
      simp at hk
    refine ⟨(y, d), mem_incident.mpr (Or.inr (Finset.mem_singleton.mpr h.symm)), ?_⟩
    simp [far, hy]

theorem plus_minus_sum (hβ : 0 < β) (hg : IsGibbsState β ν) (A : Finset (Fin N))
    (hF : Continuous F) (hxa : x ≠ a) :
    (∑ e ∈ incidentBonds {x},
      (covariance (plus A x (far x e)) (fun σ => F (σ a)) ν.toMeasure +
        covariance (minus A x (far x e)) (fun σ => F (σ a)) ν.toMeasure)) =
      ((N.val : ℝ) / β + 2 * (incidentBonds {x}).card) *
        covariance (dot A x x) (fun σ => F (σ a)) ν.toMeasure := by
  let r := dot A x x
  let X (σ : SpinConfiguration N) := F (σ a)
  let U (z : Site) (σ : SpinConfiguration N) :=
    (1 - r σ) * dot A x z σ - r σ * dot Aᶜ x z σ
  have hr : MemLp r 2 ν.toMeasure :=
    (continuous_dot A x x).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hX : MemLp X 2 ν.toMeasure :=
    (hF.comp (continuous_apply a)).memLp_of_hasCompactSupport (.of_compactSpace _)
  have he (z : Site) : covariance (U z) X ν.toMeasure =
      (covariance (plus A x z) X ν.toMeasure + covariance (minus A x z) X ν.toMeasure) -
        (covariance r X ν.toMeasure + covariance r X ν.toMeasure) := by
    have hp : MemLp (plus A x z) 2 ν.toMeasure :=
      (continuous_plus A x z).memLp_of_hasCompactSupport (.of_compactSpace _)
    have hm : MemLp (minus A x z) 2 ν.toMeasure :=
      (continuous_minus A x z).memLp_of_hasCompactSupport (.of_compactSpace _)
    have hu : U z = plus A x z + minus A x z - (r + r) := by
      funext σ
      simp only [Pi.sub_apply, Pi.add_apply, U, r, plus, minus]
      ring
    rw [hu, covariance_sub_left (hp.add hm) (hr.add hr) hX,
      covariance_add_left hp hm hX, covariance_add_left hr hr hX]
  have hv : (N.val : ℝ) * covariance r X ν.toMeasure =
      β * ∑ e ∈ incidentBonds {x}, covariance (U (far x e)) X ν.toMeasure :=
    covariance_variation hg A hxa hF
  simp only [he, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hv
  have ht := congrArg (fun q : ℝ => q / β) hv
  rw [mul_div_cancel_left₀ _ hβ.ne'] at ht
  rw [eq_sub_iff_add_eq] at ht
  rw [← ht]
  ring

theorem plus_bound (hβ : 0 < β) (hg : IsGibbsState β ν) (A : Finset (Fin N))
    (hF : Continuous F) (hxa : x ≠ a) (hxy : Neighbors x y)
    (hr : 0 ≤ covariance (dot A x x) (fun σ => F (σ a)) ν.toMeasure)
    (hp : ∀ z, 0 ≤ covariance (plus A x z) (fun σ => F (σ a)) ν.toMeasure)
    (hm : ∀ z, 0 ≤ covariance (minus A x z) (fun σ => F (σ a)) ν.toMeasure) :
    covariance (plus A x y) (fun σ => F (σ a)) ν.toMeasure ≤
      ((N.val : ℝ) / β + 12) * covariance (dot A x x) (fun σ => F (σ a)) ν.toMeasure := by
  obtain ⟨e, he, rfl⟩ := hxy.exists_incident
  have hs := Finset.single_le_sum (s := incidentBonds {x})
    (f := fun e => covariance (plus A x (far x e)) (fun σ => F (σ a)) ν.toMeasure +
      covariance (minus A x (far x e)) (fun σ => F (σ a)) ν.toMeasure)
    (fun _ _ => add_nonneg (hp _) (hm _)) he
  rw [plus_minus_sum hβ hg A hF hxa] at hs
  refine (le_add_of_nonneg_right (hm _)).trans (hs.trans (mul_le_mul_of_nonneg_right ?_ hr))
  have hc : ((incidentBonds {x}).card : ℝ) ≤ 6 := by exact_mod_cast incident_singleton_card x
  linarith only [hc]

theorem clip_bound (hβ : 0 < β) (hg : IsGibbsState β ν) (A : Finset (Fin N))
    (hF : Continuous F) (hxa : x ≠ a) (hxy : Neighbors x y)
    (hr : 0 ≤ covariance (dot A x x) (fun σ => F (σ a)) ν.toMeasure)
    (hp : ∀ z, 0 ≤ covariance (plus A x z) (fun σ => F (σ a)) ν.toMeasure)
    (hm : ∀ z, 0 ≤ covariance (minus A x z) (fun σ => F (σ a)) ν.toMeasure)
    (hε : 0 < ε)
    (hlo : 0 ≤ covariance (dot A x x + ε • clip (1 - dot A x x) (dot A x y) ε)
      (fun σ => F (σ a)) ν.toMeasure)
    (hhi : 0 ≤ covariance (plus A x y - ε • clip (1 - dot A x x) (dot A x y) ε)
      (fun σ => F (σ a)) ν.toMeasure) :
    |covariance (clip (1 - dot A x x) (dot A x y) ε) (fun σ => F (σ a)) ν.toMeasure| ≤
      (((N.val : ℝ) / β + 12) / ε) * covariance (dot A x x) (fun σ => F (σ a)) ν.toMeasure := by
  let U := clip (1 - dot A x x) (dot A x y) ε
  have hU : Continuous U :=
    (continuous_const.min ((continuous_const.sub (continuous_dot A x x)).div_const ε)).mul
      (continuous_dot A x y)
  have hu : MemLp (ε • U) 2 ν.toMeasure :=
    (hU.const_smul ε).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hX : MemLp (fun σ => F (σ a)) 2 ν.toMeasure :=
    (hF.comp (continuous_apply a)).memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [covariance_add_left ((continuous_dot A x x).memLp_of_hasCompactSupport
    (.of_compactSpace _)) hu hX, covariance_smul_left] at hlo
  rw [covariance_sub_left ((continuous_plus A x y).memLp_of_hasCompactSupport
    (.of_compactSpace _)) hu hX, covariance_smul_left] at hhi
  have hb := plus_bound hβ hg A hF hxa hxy hr hp hm
  have hk := le_mul_of_one_le_left hr (show 1 ≤ (N.val : ℝ) / β + 12 by
    linarith only [div_nonneg (Nat.cast_nonneg N.val) hβ.le])
  have he (u : ℝ) : |u| * ε = |ε * u| := by rw [abs_mul, abs_of_pos hε, mul_comm]
  rw [div_mul_eq_mul_div, le_div_iff₀ hε, he, abs_le]
  rw [add_comm] at hlo
  exact ⟨(neg_le_neg hk).trans (neg_le_iff_add_nonneg.mpr hlo), (sub_nonneg.mp hhi).trans hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end

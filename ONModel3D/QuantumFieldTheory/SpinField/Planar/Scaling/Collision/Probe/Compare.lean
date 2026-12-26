module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Compare.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.General

/-! Choose the projection tolerance after fixing the smaller distance
cutoff. The bound on separated bare links makes this tolerance uniform
in the mesh and in the larger cutoff for the three-site term. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Filter NonGaussian
open Harmonic.Spatial (point)
open Collision.Projection (Reading Close probeSites)
open Collision.Ring (link)

theorem compare_triple_bound {W : Peak.Windows} {n : ℕ} {F H : Reading} {δ ξ η L : ℝ}
    (hη : δ ≤ η) (he : Close W n δ ξ F H) (ht : TripleBound W n H η L) (hξ : ξ ≤ 1) :
    TripleBound W n F η (L+1) := by
  rintro ⟨i, j, k⟩ ha
  have hs := (le_abs_self _).trans (compare_triple he hη ha)
  have hm : triple H i j k ≤ L := ht (i,j,k) ha
  change triple F i j k ≤ L + 1
  linarith only [hs, hm, hξ]

theorem compare_at {ν : State} {z : UnitFn} {Γ : Ring.Gauge} (h : Ring.Control ν z Γ)
    (W : Peak.Windows) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ n : ℕ in Γ.net, ∀ {F H : Reading} {η C L : ℝ},
      δ ≤ η → Close W n δ ξ F H → Control W n (link ν z n) H η C L →
      (∀ i ∈ probeSites W n, ∀ j ∈ probeSites W n, δ < dist (point n i) (point n j) →
        pair (link ν z n i j) F i j ≤ (C+1) * (link ν z n i j + 1)) ∧
      TripleBound W n F η (L+1) := by
  let B := 8 * Γ.rate δ
  let D := 2 + 4*B + B^2
  have hB : 0 < B := mul_pos (by norm_num) (Γ.pos hδ)
  have hD : 1 ≤ D := by unfold D; linarith only [hB, sq_nonneg B]
  have hp := zero_lt_one.trans_le hD
  have hinv := inv_pos.mpr hp
  have hm {t : ℝ} (ht : t ≤ D) : t * D⁻¹ ≤ 1 :=
    (mul_le_mul_of_nonneg_right ht hinv.le).trans_eq (mul_inv_cancel₀ hp.ne')
  refine ⟨D⁻¹, hinv, ?_⟩
  filter_upwards [h.edge hδ] with n hn F H η C L hη he hc
  constructor
  · intro i hi j hj hij
    have h₀ : 0 ≤ link ν z n i j :=
      mul_nonneg (sq_nonneg _) (Threshold.twoPoint_nonneg h.free _)
    have h₁ : link ν z n i j ≤ B := hn i j hij.le
    have h₂ : 2 + 4 * link ν z n i j + link ν z n i j ^ 2 ≤ D :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by norm_num)))
        (pow_le_pow_left₀ h₀ h₁ 2)
    have hs := (le_abs_self _).trans ((compare_pair he hi hj hij.le h₀).trans (hm h₂))
    linarith only [hs, hc.1 i hi j hj, h₀]
  exact compare_triple_bound hη he hc.2 (by simpa only [one_mul] using hm hD)

theorem compare {ν : State} {z : UnitFn} {Δ : ℝ} (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (W : Peak.Windows) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ n : ℕ in atTop, ∀ {F H : Reading} {η C L : ℝ},
      δ ≤ η → Close W n δ ξ F H → Control W n (link ν z n) H η C L →
      (∀ i ∈ probeSites W n, ∀ j ∈ probeSites W n, δ < dist (point n i) (point n j) →
        pair (link ν z n i j) F i j ≤ (C+1) * (link ν z n i j + 1)) ∧
      TripleBound W n F η (L+1) :=
  compare_at (h.control hg) W hδ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

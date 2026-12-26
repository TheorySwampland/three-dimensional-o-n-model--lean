module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Bound.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Distance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Expand.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Factor
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Bound

/-! Unit point masses realize the rescaled site entries as a stable
table. The resulting factorial bound needs only the edge comparisons
on the given words. No separation within a single sign is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter NonGaussian
open Harmonic.Spatial (point)
open Collision.Ring (link factor)

variable {ν : State}

theorem atom_nonneg (i : Site) : 0 ≤ atom i := Finsupp.single_nonneg.mpr zero_le_one

theorem site_result (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ) :
    Stable.Result (fun P N => (site ν z n P N : ℂ)) := by
  have h := table_result hν z n atom atom atom_nonneg atom_nonneg
  have he : (fun P N => table ν z n (P.map atom) (N.map atom)) =
      (fun P N => (site ν z n P N : ℂ)) := by
    funext P N
    exact (h.symmetric.real P N).trans (congrArg Complex.ofReal (table_atom ν z n P N))
  exact he ▸ h

theorem site_bound (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (P N : List Site) (r s : Site → ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (he : ∀ i ∈ P, ∀ j ∈ N, link ν z n i j ≤ r i * s j) :
    site ν z n P N ≤ (P.length.factorial : ℝ) * (P.map r).prod * (N.map s).prod := by
  have h := site_result hν z n
  have hb := h.weighted_bound P N r s hr hs (fun i hi j hj => by
    rw [Complex.ofReal_re, site_pair hν]
    exact he i hi j hj)
  rw [h.norm_eq] at hb
  exact hb

private theorem site_dist_of_link {z : UnitFn} {δ M : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hM : 0 ≤ M)
    (he : ∀ᶠ n : ℕ in atTop, ∀ i j : Site, δ ≤ dist (point n i) (point n j) →
      link ν z n i j ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ P N : List Site,
      (∀ i ∈ P, ∀ j ∈ N, δ ≤ dist (point n i) (point n j)) →
        site ν z n P N ≤ (P.length.factorial : ℝ) * M^P.length := by
  filter_upwards [he] with n hn P N hp
  have ht := site_result hν z n
  have hb := ht.bound P N hM (fun i hi j hj => by
    rw [Complex.ofReal_re, site_pair hν]
    exact hn i j (hp i hi j hj))
  rw [ht.norm_eq] at hb
  exact hb

/-- A common bound for all lengths at a fixed separation, without
requiring the two-point function to have a homogeneous limit. -/
theorem site_dist_bound_on {z : UnitFn} {δ : ℝ} (h : SeparatedBound ν z) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, ∀ P N : List Site,
      (∀ i ∈ P, ∀ j ∈ N, δ ≤ dist (point n i) (point n j)) →
        site ν z n P N ≤ (P.length.factorial : ℝ) * M^P.length := by
  obtain ⟨M,hM,he⟩ := h.apart δ hδ
  have hm : Tendsto Harmonic.Magnetic.mesh atTop atBot :=
    Ratio.tendsto_atBot_of_vanishing (Harmonic.Magnetic.vanishing tendsto_id)
  refine ⟨M,hM,site_dist_of_link h.free hM.le ?_⟩
  filter_upwards [hm.eventually he] with n hn i j hij
  apply hn (i-j)
  change δ ≤ ((2:ℝ)^n)⁻¹ * (‖i-j‖ + 1)
  rw [Harmonic.Spatial.point_dist, dist_eq_norm, div_eq_inv_mul] at hij
  exact hij.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))

theorem site_dist_bound {z : UnitFn} {Δ δ : ℝ} (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ P N : List Site,
      (∀ i ∈ P, ∀ j ∈ N, δ ≤ dist (point n i) (point n j)) →
        site ν z n P N ≤ (P.length.factorial : ℝ) * (8 * factor Δ δ)^P.length :=
  site_dist_of_link h.free (mul_nonneg (by norm_num) (Ring.factor_pos Δ hδ).le)
    (Ring.edge_bound h hg hδ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

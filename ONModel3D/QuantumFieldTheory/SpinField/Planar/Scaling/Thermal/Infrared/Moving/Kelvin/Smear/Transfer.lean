module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Invert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Smear.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Probed
import Mathlib.Topology.MetricSpace.Thickening

/-! Patch the rounded and continuous Kelvin tests on a common compact exterior domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT Set
open scoped Topology
open Stress.Multiple.Expansion.Window (kelvin Valid)
open Uniqueness.Rank.Radial.Angular
open Uniqueness.Rank.Radial.Angular.Lattice (Angle)
open Planar.Recovery.Layer.Match.Sphere (unit)

variable {n : ℕ} {g : Fin n → RealTest}

private theorem integral_domain {D : Set (Point 2)} (z : Point 2 → Point 2)
    (h : ∀ j x, z x ∈ tsupport ⇑(g j) → x ∈ D) (F : Config 2 n → ℝ) :
    (∫ y, F y * ∏ j, g j (z (y j)) ∂Response.domain D n) =
      ∫ y, F y * ∏ j, g j (z (y j)) := by
  change (∫ y, F y * ∏ j, g j (z (y j)) ∂Measure.pi (fun _ : Fin n => volume.restrict D)) = _
  rw [← Measure.restrict_pi_pi]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  by_contra hne
  apply hy
  rw [mem_univ_pi]
  intro j
  exact h j (y j) (subset_tsupport _ (Function.mem_support.mpr
    (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).2 j (Finset.mem_univ j))))

theorem transfer {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Δ c : ℝ}
    {a b : ι → Spacing} (ha : Tendsto (fun i => (a i).val) l (𝓝 0))
    (E : ι → Angle →L[ℝ] ℝ) (q : Fin n → Bool) (hg : Valid g)
    (hcost : ∀ D : Set (Point 2), IsCompact D → (∀ x ∈ D, (1 / 2 : ℝ) < ‖x‖) →
      ∃ M : ℝ, ∀ᶠ i in l,
        MemLp (fun y => E i (plain (a i) (b i) q y)) 2 (Response.domain D n) ∧
        Response.cost (Response.domain D n) (fun y => E i (plain (a i) (b i) q y)) ≤ M)
    (ht : Tendsto (fun i => E i (smear (a i) (b i) q (kelvin (Δ / 2) ∘ g))) l (𝓝 c)) :
    Tendsto (fun i => ∫ z, E i (Response.mark Δ unit (a i) (b i) q z) * Response.tensor g z)
      l (𝓝 c) := by
  let f := kelvin (Δ / 2) ∘ g
  let F (i : ι) (y : Config 2 n) := E i (plain (a i) (b i) q y)
  have hf := exterior Δ (fun _ => 0) hg
  have hfc (j : Fin n) : HasCompactSupport ⇑(f j) := hf.compact j
  let K : Set (Point 2) := ⋃ j, tsupport ⇑(f j)
  have hK : IsCompact K := isCompact_iUnion hfc
  let U : Set (Point 2) := {x | (1 / 2 : ℝ) < ‖x‖}
  have hKU : K ⊆ U := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hr : 1 < Critical.Interaction.radius x := hf.outer j x hj
    change (1 / 2 : ℝ) < ‖x‖
    refine (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_
    rw [mul_comm]
    exact hr.trans_le (Collision.Ring.radius_le_two_norm x)
  obtain ⟨δ, hδ, hDU⟩ :=
    hK.exists_cthickening_subset_open (isOpen_lt continuous_const continuous_norm : IsOpen U) hKU
  let D := Metric.cthickening δ K
  have hD : IsCompact D := hK.cthickening
  obtain ⟨M, hM⟩ := hcost D hD fun _ hx => hDU hx
  have hnear (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in l, ∀ x : Point 2, dist (round (a i) x) x < ε := by
    filter_upwards [ha.eventually_lt_const hε] with i hi x
    rw [dist_eq_norm]
    exact (Stress.Shear.Net.Quadrature.distance (a i) x).trans_lt hi
  have hm (i : ι) : Measurable (round (a i)) :=
    (measurable_of_countable (Stress.position (a i))).comp (measurable_translationSite (a i))
  have hrounded : Tendsto (fun i => ∫ y, F i y *
      ∏ j, f j (round (a i) (y j)) ∂Response.domain D n) l (𝓝 c) := by
    refine ht.congr' ?_
    filter_upwards [hnear δ hδ] with i hi
    have h (j : Fin n) (x : Point 2) (hx : round (a i) x ∈ tsupport ⇑(f j)) : x ∈ D :=
      Metric.mem_cthickening_of_dist_le x _ δ K (mem_iUnion.mpr ⟨j, hx⟩)
        (by rw [dist_comm]; exact (hi x).le)
    rw [integral (E i) (a i) (b i) q hfc, integral_domain (round (a i)) h (F i)]
    exact integral_congr_ae (.of_forall fun y => mul_comm _ (F i y))
  have hlimit := Quadrature.transfer (M := M) hD (fun ε hε => (hnear ε hε).mono
    fun _ hi x _ => hi x) hm f F hM hrounded
  refine hlimit.congr' (.of_forall fun i => ?_)
  exact (integral_domain (g := f) id (fun j _ hx => Metric.self_subset_cthickening K
    (mem_iUnion.mpr ⟨j, hx⟩)) (F i)).trans (invert (E i) Δ (a i) (b i) q hg).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin
end

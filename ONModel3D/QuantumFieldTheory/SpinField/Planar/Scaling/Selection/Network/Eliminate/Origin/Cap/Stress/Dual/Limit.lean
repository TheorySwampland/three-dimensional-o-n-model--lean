module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Dual.Observer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Shape
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform finite-width stress approximation away from both boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν}

namespace Dual

variable {W : Fin 3 → Fin 3 → Table} {κ M δ r ρ : ℝ} {a y : Point 2}
    (S : View hν F p s T W κ M δ R₀ r a Λ)

include S

theorem View.compare {L : Set (Point 2)} (hL : IsCompact L) (h : ∀ y ∈ L, Free R₀ r a y)
    {η : ℝ} (hη : 0 < η) :
    ∃ b > (0:ℝ), ∀ e ∈ Set.Ioo 0 b, ∀ e' ∈ Set.Ioo 0 b, ∀ y ∈ L, ∀ i j,
      dist (Λ (place y (scaled Δ e (W i j)))) (Λ (place y (scaled Δ e' (W i j)))) < η := by
  obtain ⟨ρ,hρ,hm⟩ := compact_margin hL h
  obtain ⟨B,hB⟩ := hL.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨K,hK,hb⟩ := S.observer.bound (|B|+ρ) (by positivity)
  have hk : 0 < K := one_pos.trans_le hK
  obtain ⟨b,hb₁,hb₂⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 0, b ∈ Set.Ioo 0 (ρ/2) from
    Ioo_mem_nhdsGT (half_pos hρ)).and
      (seed_compare S.templates S.raw S.probe S.cluster hρ (div_pos (half_pos hη) hk))).exists
  refine ⟨b,hb₁.1,fun e he e' he' y hy i j => ?_⟩
  have hc := Submodule.sub_mem _ (scaled_ball S.templates i j (ρ := ρ) he.1
    (by linarith only [he.2,hb₁.2])) (scaled_ball S.templates i j he'.1
      (by linarith only [he'.2,hb₁.2]))
  have hh : ‖y‖ ≤ B := hB y hy
  have ht := hb hρ hc (hm y hy).1 (hm y hy).2 (add_le_add_left (hh.trans (le_abs_self _)) _)
    (hb₂ e e' he.1 he.2.le he'.1 he'.2.le (.inr (i,j)))
  rw [map_sub,map_sub,mul_div_cancel₀ _ hk.ne'] at ht
  rw [Real.dist_eq]
  exact ht.trans_lt (half_lt_self hη)

theorem View.entry_limit (hy : Free R₀ r a y) (i j : Fin 3) :
    Tendsto (fun e => Λ (place y (scaled Δ e (W i j)))) (𝓝[>] 0)
      (𝓝 (tensorAt Λ Δ W (Fin.elim0 : Fin 0 → Mark) 0 y i j)) := by
  let f (e : ℝ) := Λ (place y (scaled Δ e (W i j)))
  have hlim : ∃ z, Tendsto f (𝓝[>] 0) (𝓝 z) := by
    refine cauchy_map_iff_exists_tendsto.mp (cauchy_map_iff.mpr ⟨inferInstance,?_⟩)
    refine tendsto_uniformity_iff_dist_tendsto_zero.mpr (Metric.tendsto_nhds.mpr fun η hη => ?_)
    obtain ⟨b,hb,ht⟩ := S.compare (isCompact_singleton (x := y)) (by simpa using hy) hη
    filter_upwards [(eventually_mem_set.mpr (Ioo_mem_nhdsGT hb)).prod_mk
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT hb))] with q hq
    rw [dist_zero_right,Real.norm_of_nonneg dist_nonneg]
    exact ht _ hq.1 _ hq.2 y rfl i j
  obtain ⟨z,hz⟩ := hlim
  have he : Tendsto (fun e : Fin 1 → ℝ => e 0) (fine 1) (𝓝[>] 0) :=
    tendsto_eval_pi (fun _ => 𝓝[>] (0:ℝ)) 0
  have h₁ : Tendsto (fun e => Λ (array Δ W e
      (Fin.cons (.inr (i,j)) (Fin.elim0 : Fin 0 → Mark)) (Fin.cons y (0 : Config 2 0))))
      (fine 1) (𝓝 z) := by
    refine (hz.comp he).congr fun e => ?_
    simp only [array,Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.prod_empty,mul_one,
      Fin.cons_zero,Function.comp_apply]
    rfl
  have h₂ : tensorAt Λ Δ W (Fin.elim0 : Fin 0 → Mark) 0 y i j = z :=
    tendsto_nhds_unique (tendsto_nhds_limUnder ⟨z,h₁⟩) h₁
  rw [h₂]
  exact hz

theorem View.uniform {L : Set (Point 2)} (hL : IsCompact L) (h : ∀ y ∈ L, Free R₀ r a y)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ y ∈ L, ∀ i j,
      dist (Λ (place y (scaled Δ e (W i j))))
        (tensorAt Λ Δ W (Fin.elim0 : Fin 0 → Mark) 0 y i j) ≤ η := by
  obtain ⟨b,hb,hc⟩ := S.compare hL h hη
  filter_upwards [Ioo_mem_nhdsGT hb] with e he y hy i j
  refine le_of_tendsto (tendsto_const_nhds.dist (S.entry_limit (h y hy) i j)) ?_
  filter_upwards [Ioo_mem_nhdsGT hb] with e' he' using (hc e he e' he' y hy i j).le

end Dual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end

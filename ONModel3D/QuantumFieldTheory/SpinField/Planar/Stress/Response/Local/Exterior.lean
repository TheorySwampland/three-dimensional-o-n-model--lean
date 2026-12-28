module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Packet

/-! Comparison against the magnetic product for a perturbation localized
at the root. The compact set of possible roots is fixed before choosing
the prediction radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian
open Cell


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {X : Observable} {K : Set (Point 2)} {u : Test}

/-- The possible root cells are disjoint from both magnetic windows
with their chosen support margin. -/
structure Exterior (d : Buffer u) (K : Set (Point 2)) : Prop where
  compact : IsCompact K
  left : Disjoint K d.left
  right : Disjoint K d.right

def domain (d : Buffer u) (K : Set (Point 2)) : Set (Config 2 3) :=
  {p | p 0 ∈ K ∧ p 1 ∈ d.left ∧ p 2 ∈ d.right}

variable {d : Buffer u}

theorem Exterior.compact_domain (h : Exterior d K) : IsCompact (domain d K) := by
  have he : domain d K = {y : Config 2 3 | ∀ i : Fin 3,
      y i ∈ ![K, d.left, d.right] i} := by
    ext y
    simp [domain, Fin.forall_fin_succ]
  rw [he]
  apply isCompact_pi_infinite
  intro i
  fin_cases i
  · exact h.compact
  · exact d.compact_left
  · exact d.compact_right

theorem Exterior.distinct (h : Exterior d K) :
    ∀ p ∈ domain d K, Function.Injective p := by
  intro p hp
  have he : p 0 ≠ p 1 := fun e =>
    Set.disjoint_left.mp h.left hp.1 (e.symm ▸ hp.2.1)
  have hf : p 0 ≠ p 2 := fun e =>
    Set.disjoint_left.mp h.right hp.1 (e.symm ▸ hp.2.2)
  rw [← Fin.cons_self_tail p, Fin.cons_injective_iff]
  refine ⟨?_, d.pair_injective _ hp.2⟩
  rintro ⟨i, hi⟩
  fin_cases i
  · exact he hi.symm
  · exact hf hi.symm

theorem Exterior.comparison_uniform (h : Exterior d K) (hν : IsFreeBoundaryState betaChi ν)
    (hw : WallComparison ν) (hp : SpinPrediction z) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ r : ℝ, |r| ≤ 1 → (mesh n).val + 7 * |r| ≤ d.radius →
      ∀ x : Site, position (mesh n) x ∈ K →
      ∀ X : Observable, Measurable X → Integrable X ν.toMeasure →
        DependsOn X (box ⌊ρ * n⌋₊ : Set Site) →
          |packet ν z (mesh n) X x u r| ≤ C * prediction X ⌊ρ * n⌋₊ := by
  obtain ⟨ρ, hρ, C, hC, hc⟩ := three_box hν hw hp _ h.compact_domain h.distinct
  obtain ⟨D, hD, hd⟩ := coeff_bound u.compact_left
  obtain ⟨E, hE, he⟩ := coeff_bound u.compact_right
  refine ⟨ρ, hρ, D * E * C, by positivity, ?_⟩
  filter_upwards [hc, hd, he] with n hc' hd' he' r hr' hδ x hx X hm hi hs
  have hb (y) (hy : y ∈ sites (mesh n) u.left u.compact_left r)
      (t) (ht : t ∈ sites (mesh n) u.right u.compact_right r) :
      position (mesh n) ∘ ![x,y,t] ∈ domain d K :=
    ⟨hx, sites_mem u.compact_left hδ hy, sites_mem u.compact_right hδ ht⟩
  refine (packet_bound hν hi z (mesh n) x u r
    (fun y hy t ht => hc' _ (hb y hy t ht) X hm hi hs (fun _ => 0))).trans ?_
  rw [mul_assoc (D * E)]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC.le (prediction_nonneg _ _))
  exact mul_le_mul (hd' _ hr' _) (he' _ hr' _) (Finset.sum_nonneg
    (fun _ _ => abs_nonneg _)) hD.le

theorem Exterior.comparison (h : Exterior d K) (hν : IsFreeBoundaryState betaChi ν)
    (hw : WallComparison ν) (hp : SpinPrediction z)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ x : Site, position (mesh n) x ∈ K →
      ∀ X : Observable, Measurable X → Integrable X ν.toMeasure →
        DependsOn X (box ⌊ρ * n⌋₊ : Set Site) →
          |packet ν z (mesh n) X x u (r n)| ≤ C * prediction X ⌊ρ * n⌋₊ := by
  obtain ⟨ρ, hρ, C, hC, hc⟩ := h.comparison_uniform hν hw hp
  have ht : Tendsto (fun n => (mesh n).val + 7 * |r n|) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero, zero_add] using mesh_vanishing.add (hr.abs.const_mul 7)
  refine ⟨ρ, hρ, C, hC, ?_⟩
  filter_upwards [hc, ht.eventually_le_const d.pos,
    hr.abs.eventually_le_const (by norm_num : |(0 : ℝ)| < 1)] with n hn hδ hu
  exact hn _ hu hδ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local
end

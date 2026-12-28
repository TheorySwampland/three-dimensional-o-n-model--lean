module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Joint.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Joint.Graph

/-!
# Embedding a family of cuts in a larger volume

The graph being cut may itself be an arm of a larger graph. Extra
coordinates remain independent Haar variables throughout the comparison.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Joint

open Construction.WallGate

variable {K : Type} [Fintype K] {Ω Γ : Finset Site}
    {D S T : K → Finset Site} {C : K → ℝ} {β : ℝ}

theorem separates_induced (hf : Family Γ D S T) (hΓ : Γ ⊆ Ω)
    (o : ↥Ω) (hβ : 0 ≤ β) :
    Separates (first o) (last o) (XY.freeCoupling β Γ Ω) (retained β Ω D)
      (region Ω (unionOf S)) (region Ω (unionOf D \ unionOf T)) (region Ω (unionOf T)) := by
  have hm (e : ↥(incidentBonds Ω)) (he : retained β Ω D e ≠ 0) :
      e.val.1 ∈ Γ ∧ target e.val ∈ Γ := by
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have ha : e.val.1 ∈ D k ∧ target e.val ∈ D k := by
      by_contra hn
      exact hk (ite_eq_right hn)
    exact ⟨hf.contains k ha.1, hf.contains k ha.2⟩
  have hlo (e : ↥(incidentBonds Ω)) : 0 ≤ retained β Ω D e :=
    Finset.sum_nonneg fun _ _ => XY.freeCoupling_nonneg hβ _ _ _
  refine ⟨region_mono hf.observation_subset,
    region_disjoint (Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 hy),
    hlo, ?_, ?_, ?_⟩
  · intro e
    by_cases he : retained β Ω D e = 0
    · exact he.trans_le (XY.freeCoupling_nonneg hβ _ _ _)
    exact hf.retained_le hβ ⟨e.val, mem_incident.mpr (Or.inl (hm e he).1)⟩
  · intro e he
    obtain ⟨hx, hy⟩ := hm e he
    have h := hf.retained_mem (β := β) ⟨_, hx⟩ ⟨e.val, mem_incident.mpr (Or.inl hx)⟩ he
    simpa only [first, last, index, Finset.mem_union, mem_region, dite_eq_left hx,
      dite_eq_left hy, dite_eq_left (hΓ hx), dite_eq_left (hΓ hy)] using h
  · intro e he
    by_cases h : e.val.1 ∈ Γ ∧ target e.val ∈ Γ
    · refine hf.retained_incident hβ ⟨_, h.1⟩ ⟨e.val, mem_incident.mpr (Or.inl h.1)⟩ ?_
      simpa only [first, last, index, mem_region, dite_eq_left h.1,
        dite_eq_left h.2, dite_eq_left (hΓ h.1), dite_eq_left (hΓ h.2)] using he
    · have hz : retained β Ω D e = 0 := by_contra fun hn => h (hm e hn)
      rw [hz]
      exact (ite_eq_right h).symm

theorem family_marginal (hf : Family Γ D S T) (hΓ : Γ ⊆ Ω) (o : ↥Ω)
    (hβ : 0 ≤ β) (hc : ∀ k, 0 < C k) (hp : ∀ k, Cost β (D k) (S k) (T k) (C k))
    (a : ↥Ω → Circle) :
    marginal (region Ω (unionOf S)) (induced β o Γ) a ≤
      (∏ k, C k) * ∏ k, marginal (region Ω (S k)) (induced β o (D k)) a := by
  let W (k : K) := induced β o (D k)
  let A (k : K) := region Ω (D k)
  let U := region Ω (unionOf S)
  let V := region Ω (unionOf T)
  have hu (k : K) : U ∩ A k = region Ω (S k) := by
    rw [← region_inter, hf.inter hf.observed]
  have hv (k : K) : V ∩ A k = region Ω (T k) := by
    rw [← region_inter, hf.inter hf.boundary]
  have hd : Pairwise fun k l => Disjoint (A k) (A l) :=
    fun _ _ h => region_disjoint (hf.separated h)
  have hw (k) : Positive (W k) := positive_graph _ _ _
  have hdep (k) : Reads (W k) (A k) := induced_depends β o ((hf.contains k).trans hΓ)
  have hh : PinBound (graphWeight (first o) (last o) (retained β Ω D)) U V (∏ k, C k) := by
    rw [retained_weight]
    apply PinBound.product hd (fun k => (hw k).cont) (fun k => (hw k).pos) hdep
    intro k
    rw [hu, hv]
    exact (hp k).pinBound o ((hf.contains k).trans hΓ)
  refine (marginal_upper (separates_induced hf hΓ o hβ)
    (Finset.prod_pos fun k _ => hc k) hh a).trans_eq ?_
  rw [retained_weight]
  congr 1
  change marginal U (fun z => ∏ k, W k z) a = _
  rw [marginal, pinned_independent_prod hd (fun k => (hw k).cont) hdep,
    integral_independent_prod hd (fun k => (hw k).cont) hdep, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun k _ => by rw [hu]; rfl

theorem family_estimate (hf : Family Γ D S T) (hΓ : Γ ⊆ Ω) (o : ↥Ω)
    (hβ : 0 ≤ β) (hc : ∀ k, 0 < C k) (hp : ∀ k, Cost β (D k) (S k) (T k) (C k))
    {F : K → Table ↥Ω} (hF : ∀ k, Continuous (F k)) (hn : ∀ k z, 0 ≤ F k z)
    (hr : ∀ k, Reads (F k) (region Ω (S k))) :
    average (induced β o Γ) (fun z => ∏ k, F k z) ≤
      (∏ k, C k) * ∏ k, average (induced β o (D k)) (F k) := by
  exact product_upper (separates_induced hf hΓ o hβ)
    (D := fun k => region Ω (D k)) (W := fun k => induced β o (D k))
    (F := F) (fun _ _ hij => region_disjoint (hf.separated hij))
    (fun _ => continuous_graphWeight _ _ _) (fun _ => graphWeight_pos _ _ _)
    (fun k => induced_depends β o ((hf.contains k).trans hΓ)) (retained_weight β o D) hc
    (fun k => by rw [← region_inter, ← region_inter, hf.inter hf.observed,
      hf.inter hf.boundary]; exact (hp k).pinBound o ((hf.contains k).trans hΓ))
    hF hn (fun k => by rw [← region_inter, hf.inter hf.observed]; exact hr k)

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end

module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Gap
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Isolated
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Null
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalZero
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Propagation

/-! The current tested by a curl has zero mean against every product of fields with
separated supports. Translations across gaps, in which coinciding points stay
together, carry the vanishing across a coordinate plane to every configuration
with an isolated first point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System

open Filter QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase.Wick
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)
open scoped Topology

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m : ℝ} (S : System 𝒜 κ c m) {n : ℕ}

/-- The form with a curl in the first slot vanishes near every configuration whose
first point is isolated. -/
theorem localZero_curl (j : Fin 3) (a : Fin n → Option (Fin 3)) {x : Config 2 (n+1)}
    (hx : ∀ i, i ≠ 0 → x i ≠ x 0) :
    LocalZero (S.form (Fin.cons (curlSlot j) fun i =>
      LinearMap.single ℝ (fun _ : Option (Fin 3) => RealTest) (a i))) x := by
  let L : Fin (n+1) → RealTest →ₗ[ℝ] Test := Fin.cons (curlSlot j) fun i =>
    LinearMap.single ℝ (fun _ : Option (Fin 3) => RealTest) (a i)
  have hL : ∀ i, IsSlot (L i) := Fin.cases (isSlot_curl j) fun i => isSlot_single (a i)
  refine gapInvariant_isolated (S.gapAnalytic hL).invariant 0 (fun z h0 h1 => ?_) hx
  have ht : ∀ᶠ e in 𝓝 (0 : Point 2), ∀ i : Fin (n+1),
      (i = 0 → (z i + e) 0 < 0) ∧ (i ≠ 0 → 0 < (z i + e) 0) := by
    refine eventually_all.mpr fun i => ?_
    have hc : Tendsto (fun e : Point 2 => (z i + e) 0) (𝓝 0) (𝓝 (z i 0)) := by
      have h : Continuous fun e : Point 2 => (z i + e) 0 :=
        (continuous_apply 0).comp (continuous_const.add continuous_id)
      simpa only [add_zero] using h.tendsto 0
    by_cases hi : i = 0
    · subst hi
      filter_upwards [hc.eventually (gt_mem_nhds h0)] with e he
      exact ⟨fun _ => he, fun h => (h rfl).elim⟩
    · filter_upwards [hc.eventually (lt_mem_nhds (h1 i hi))] with e he
      exact ⟨fun h => (hi h).elim, fun _ => he⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨δ, hδ, fun f hf hn => ?_⟩
  have hs (i : Fin (n+1)) (y : Point 2) (hy : f i y ≠ 0) :
      (i = 0 → y 0 < 0) ∧ (i ≠ 0 → 0 < y 0) := by
    have hd : dist (y - z i) 0 < δ := by
      rw [dist_zero_right, ← dist_eq_norm]
      exact hn i y hy
    simpa only [add_sub_cancel] using hball hd i
  rw [form_apply, Fin.prod_univ_succ]
  have hc := (isSlot_curl j).compact (hf 0)
  refine S.mean_eq_zero_of_side (h := Pi.single j (f 0)) ?_ (fun i y hy => ?_)
    (fun i => hc (some i)) (v := fun i => Pi.single (a i) (f i.succ)) ?_ fun i b y hy => ?_
  · intro i
    by_cases hi : i = j
    · subst hi
      simpa using hf 0
    · rw [Pi.single_eq_of_ne hi]
      exact HasCompactSupport.zero
  · refine zero_of_side (isSlot_curl j) (.axis 0) one_ne_zero (a := 0) (fun x hx => ?_) (some i) ?_
    · by_contra h
      exact ((hs 0 x h).1 rfl).not_gt (by rwa [one_mul] at hx)
    · rwa [one_mul]
  · exact fun i => (isSlot_single (a i)).compact (hf i.succ)
  · refine zero_of_side (isSlot_single (a i)) (.axis 0) (ε := -1) (by norm_num) (a := 0)
      (fun x hx => ?_) b ?_
    · by_contra h
      have := (hs i.succ x h).2 (Fin.succ_ne_zero i)
      change 0 < -1 * x 0 at hx
      linarith only [this, hx]
    · change 0 ≤ -1 * y 0
      linarith only [hy]

/-- One component of the curl against scalar slots with separated supports. -/
theorem separated_slots (j : Fin 3) (a : Fin n → Option (Fin 3)) {g : RealTest}
    (hg : HasCompactSupport (⇑g)) {f : Fin n → RealTest} (hf : ∀ i, HasCompactSupport (⇑(f i)))
    (hd : ∀ i, Disjoint (tsupport (⇑g)) (tsupport (⇑(f i)))) :
    S.mean (S.field (curlSlot j g) * ∏ i, S.field (Pi.single (a i) (f i))) = 0 := by
  have h := eq_zero_of_localZero (S.form (Fin.cons (curlSlot j) fun i =>
    LinearMap.single ℝ (fun _ : Option (Fin 3) => RealTest) (a i))) (Fin.cons g f)
    (Fin.cases hg hf) fun x hx => S.localZero_curl j a fun i hi he => ?_
  · rwa [form_apply, Fin.prod_univ_succ] at h
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi
    exact Set.disjoint_left.mp (hd k) (hx 0) (he ▸ hx k.succ)

theorem separated {h : Fin 3 → RealTest} (hh : Compact h) (v : Fin n → Test)
    (hv : ∀ i, Compact (v i))
    (hd : ∀ i a j, Disjoint (tsupport (⇑(h j))) (tsupport (⇑(v i a)))) :
    S.mean (S.field (cur (curl h)) * ∏ i, S.field (v i)) = 0 := by
  classical
  have h1 : cur (curl h) = ∑ j, curlSlot j (h j) := by
    change (cur ∘ₗ curlLinear) h = _
    conv_lhs => rw [← Finset.univ_sum_single h]
    rw [map_sum]
    rfl
  have h2 (i : Fin n) : S.field (v i) = ∑ a, S.field (Pi.single a (v i a)) := by
    rw [← map_sum, Finset.univ_sum_single]
  rw [h1, map_sum, Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_univ_sum,
    Finset.sum_mul_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_sum]
  exact Finset.sum_eq_zero fun a _ => S.separated_slots j a (hh j) (fun i => hv i (a i))
    fun i => hd i (a i) j

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System
end

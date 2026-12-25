module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Pair

/-! Tables with double labels in a box and two far windows of equal sign,
arrival/remote.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Filter Finset MeasureTheory
open Duration (Window windowed two unit)
open Growth (envelope triple)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
  {a b A B C : ℝ} {R₀ : ℕ}

/-- Two far windows are read by the box like ordinary labels at its distance. -/
theorem far_reading (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (p : IsProfile i j ν A B C R₀)
    (ha : 0 < a) : ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ (R S : ℕ), 0 < S → R₀ ≤ R → 1 ≤ R →
      512 * (R:ℝ) ≤ a * S → ∀ f : Bool → Window, (∀ o, IsRemote a b S (f o)) →
        Leg.Reading i j ν (5 / 4) K √(axial i j ν R) (envelope i j ν (5 / 4) (4 * R))
          {x | radius x ≤ 4 * R} f (fun o => κ * √R / S * total (f o)) univ ∅ := by
  obtain ⟨K₁, hK₁, h1⟩ := remote_mixed (a := a) (b := b) h hij p ha
  obtain ⟨K₂, hK₂, h2⟩ := remote_both (a := a) (b := b) h hij p ha
  obtain ⟨hA, hB, -⟩ := p.pos
  set κ := 4 * B / a / √A
  have hκ : 0 < κ := by positivity
  refine ⟨K₁ / κ + K₂ / κ ^ 2, κ, by positivity, hκ, fun R S hS hR₀ hR1 hR f hf => ?_⟩
  have hS' : (0:ℝ) < S := Nat.cast_pos.mpr hS
  have hR' : (0:ℝ) < R := by exact_mod_cast hR1
  have hF (o : Bool) := (hf o).total_pos.le
  have pr := Growth.profile h hij
  have hw (o : Bool) : 0 ≤ κ * √R / S * total (f o) := mul_nonneg (by positivity) (hF o)
  refine ⟨fun o => ⟨(hf o).nonneg, (hf o).nonzero⟩, hw, ⟨Real.sqrt_nonneg _, ?_⟩,
    (pr.envelope_pos (by omega)).le, fun o z hz => ?_, fun o _ o' ho' => by simp at ho',
    fun o x hx z hz hzx => ?_, fun x hx o o' ho hoo => ?_⟩
  · refine (Real.sqrt_le_sqrt ((le_abs_self _).trans
      (Growth.abs_charge_le_one hij h.stationary 1 _))).trans_eq Real.sqrt_one
  · refine (remote_inner h hij p ha hS hR (hf o) hz).trans ?_
    have h3 : √A ≤ √(axial i j ν R) * √R := by
      rw [← Real.sqrt_mul (Growth.axial_pos h hij R).le]
      refine Real.sqrt_le_sqrt ?_
      have := p.lower R hR1
      rwa [div_le_iff₀ hR'] at this
    calc 4 * B / a / S * total (f o) = κ * √A / S * total (f o) := by
          simp only [κ]; field_simp
      _ ≤ κ * (√(axial i j ν R) * √R) / S * total (f o) := by
          have := hF o; gcongr
      _ = _ := by ring
  · refine (h1 R S hS hR (f o) (hf o) x z hx hz hzx).trans ?_
    have ht1 : 1 ≤ radius (z - x) := Nat.one_le_iff_ne_zero.mpr fun h0 =>
      hzx (sub_eq_zero.mp (Growth.radius_eq_zero.mp h0))
    have hE := (pr.envelope_pos (ρ := 5 / 4) ht1).le
    have h3 := hw o
    calc _ = K₁ / κ * (envelope i j ν (5 / 4) (radius (z - x)) *
            (√(axial i j ν (radius (z - x))) * (κ * √R / S * total (f o)))) := by field_simp
      _ ≤ (K₁ / κ + K₂ / κ ^ 2) * _ := by
          refine mul_le_mul (le_add_of_nonneg_right (by positivity)) ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) h3) hE
  · refine (h2 R S hS hR₀ hR1 hR (f o) (f o') (hf o) (hf o') x hx).trans ?_
    have hE := (pr.envelope_pos (ρ := 5 / 4) (by omega : 1 ≤ 4 * R)).le
    have h3 := mul_nonneg (hw o) (hw o')
    have h4 := Real.sq_sqrt hR'.le
    calc _ = K₂ / κ ^ 2 * (envelope i j ν (5 / 4) (4 * R) *
            (κ * √R / S * total (f o) * (κ * √R / S * total (f o')))) := by
          field_simp
          rw [h4]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
          (mul_nonneg hE h3)

/-- The separation of three sites. -/
def gap (x : Fin 3 → Site) (k : Fin 3) : ℕ :=
  max 1 (min (radius (x k - x (k + 1))) (radius (x k - x (k + 2))))

theorem gap_le (x : Fin 3 → Site) {k l : Fin 3} (h : k ≠ l) : gap x k ≤ max 1 (radius (x k - x l)) := by
  refine max_le_max le_rfl ?_
  have : l = k + 1 ∨ l = k + 2 := by revert h; revert k l; decide
  rcases this with rfl | rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- Three double labels and two far windows. -/
theorem third_table (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (p : IsProfile i j ν A B C R₀)
    (ha : 0 < a) : ∃ K : ℝ, 0 < K ∧ ∀ (R S : ℕ), 0 < S → R₀ ≤ R → 1 ≤ R →
      512 * (R:ℝ) ≤ a * S → ∀ f g : Window, IsRemote a b S f → IsRemote a b S g →
        ∀ x : Fin 3 → Site, (∀ k, x k ∈ box R) →
          windowed i j ν {unit (x 0), unit (x 0), f, g}
            {unit (x 1), unit (x 1), unit (x 2), unit (x 2)} ≤
              K * R / S ^ 2 * (∏ k, envelope i j ν (5 / 4) (gap x k)) * (total f * total g) := by
  obtain ⟨K, κ, hK, hκ, hr⟩ := far_reading (a := a) (b := b) h hij p ha
  obtain ⟨T, hT, ht⟩ := Leg.table_bound h hij (by norm_num : (0:ℝ) ≤ 5 / 4) 5 K
  refine ⟨T * κ ^ 2, by positivity, fun R S hS hR₀ hR1 hR f g hf hg x hx => ?_⟩
  have pr := Growth.profile h hij
  have hrad (k : Fin 3) : radius (x k) ≤ R :=
    QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.radius_le.mpr (hx k)
  have hgap (k : Fin 3) : gap x k ≤ 2 * R := by
    refine max_le (by omega) ((min_le_left _ _).trans ?_)
    have h1 := Growth.radius_triangle (x k) 0 (x (k + 1))
    rw [sub_zero, zero_sub, Growth.radius_neg] at h1
    have := hrad k; have := hrad (k + 1); omega
  have hg1 (k : Fin 3) : 1 ≤ gap x k := le_max_left _ _
  have h1 := ht x (gap x) (fun o => bif o then g else f)
    (fun o => κ * √R / S * total (bif o then g else f)) √(axial i j ν R)
    (envelope i j ν (5 / 4) (4 * R)) {x | radius x ≤ 4 * R} {0} {1, 2} univ ∅
    (hr R S hS hR₀ hR1 hR _ fun o => by cases o <;> assumption) hg1
    (fun k s hs => by
      have h2 := Growth.radius_add (x k) (axis s)
      rw [Growth.radius_axis] at h2
      have := hrad k; have := hgap k
      exact show radius (x k + axis s) ≤ 4 * R by omega)
    (fun k l hkl => gap_le x hkl)
    (fun k => Real.sqrt_le_sqrt (Growth.axial_anti h hij (by have := hgap k; omega)))
    (fun k => pr.envelope_anti (by norm_num) (hg1 k) ((hgap k).trans (by omega)))
    (by decide) (by simp) (by decide)
  have e1 : Leg.doubledWindow x (fun o => bif o then g else f) {(0 : Fin 3)} (univ : Finset Bool) =
      {unit (x 0), unit (x 0), f, g} := by
    have : (univ : Finset Bool).val = {false, true} := by decide
    simp only [Leg.doubledWindow, this, Finset.singleton_val, Multiset.map_singleton,
      Multiset.insert_eq_cons, Multiset.map_cons, Bool.cond_false, Bool.cond_true]
    rfl
  have e2 : Leg.doubledWindow x (fun o => bif o then g else f) {(1 : Fin 3), 2} (∅ : Finset Bool) =
      {unit (x 1), unit (x 1), unit (x 2), unit (x 2)} := by
    have : ({(1 : Fin 3), 2} : Finset (Fin 3)).val = {1, 2} := by decide
    simp only [Leg.doubledWindow, this, Finset.empty_val, Multiset.map_zero, add_zero,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    simp only [← Multiset.singleton_add]
    abel
  rw [e1, e2] at h1
  refine h1.trans (le_of_eq ?_)
  have e3 : ({0} ∪ {1, 2} : Finset (Fin 3)) = univ := by decide
  rw [e3, union_empty, Fintype.prod_bool]
  simp only [Bool.cond_false, Bool.cond_true]
  have h4 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) R)
  field_simp
  rw [h4]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end

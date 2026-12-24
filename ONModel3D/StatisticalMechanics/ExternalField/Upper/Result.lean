module

public import ONModel3D.StatisticalMechanics.ExternalField.Upper.Boundary
public import ONModel3D.StatisticalMechanics.ExternalField.Upper.Jensen
public import ONModel3D.StatisticalMechanics.ExternalField.Upper.Sparse

/-! The upper comparison for every exterior configuration. Choose the
translates whose conditional mean is too large after the exterior is
fixed. The surface cost is negligible for a large packed cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {N : ℕ+}

open Upper
open PhaseDiagram PhaseDiagram.Pressure
open PhaseDiagram.XY.Current (Packing packing)

/-- The excess of the conditional means at packed positions of one cube. -/
theorem Upper.excess_le {β h p δ s : ℝ} (e : Fin N) {S : Finset Site} {z l : Profile N}
    (hz : ∀ x ∉ S, z x = 0) (hl : ∀ x ∉ S, l x = 0) (hs : 0 < s) {r : ℕ} {A : Finset Site}
    (hS : ∀ x ∈ A, move x S ⊆ box (r+1))
    (hd : ∀ T ⊆ A, pressure β (box (r+1)) (axial e h + ∑ x ∈ T, moved x z)
        (∑ x ∈ T, moved x l) - pressure β (box (r+1)) (axial e h) 0 ≤
      ∑ x ∈ T, (gain β e h (box (r+1)) (moved x z) (moved x l) + δ))
    (hg : ∀ x ∈ A, |gain β e h (box (r+1)) (moved x z) (moved x l) - p| ≤ δ)
    (σ : SpinConfiguration N) :
    ∑ x ∈ A, max 0 (fieldResample β (unit e) h (box (r+1))
        ((windowTest S z l).comp ⟨_, continuous_shift x⟩) σ - Real.exp p) ≤
      248 * |β| * ((box (r+1) \ box r).card : ℝ) / s +
        A.card * (max 0 (Real.exp (p + 2 * δ) + s * ‖windowTest S z l‖^2 - Real.exp p)) := by
  classical
  let Λ := box (r+1)
  let F := windowTest S z l
  let G (x : Site) (η : Pattern N Λ) : ℝ := F (shift x (fillRegion Λ σ η))
  let f (x : Site) := fieldResample β (unit e) h Λ (F.comp ⟨_, continuous_shift x⟩) σ
  let J := A.filter fun x => Real.exp p < f x
  have hG (x : Site) : Continuous (G x) :=
    F.continuous.comp ((continuous_shift x).comp (continuous_fill Λ σ))
  have h0 (x η) : 0 ≤ G x η := (Real.exp_pos _).le
  have hB (x η) : G x η ≤ ‖F‖ := (le_abs_self _).trans (F.norm_coe_le_norm _)
  have hf (x : Site) :
      ∫ η, G x η ∂(patternField β (unit e) h Λ fun y => (σ y).val).toMeasure = f x :=
    integral_patternField _ _ _ _ _ _
  have hJ : J ⊆ A := Finset.filter_subset _ _
  have hprod : (∫ η, ∏ x ∈ J, (1 + s * G x η)
      ∂(patternField β (unit e) h Λ fun y => (σ y).val).toMeasure) ≤
      Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ)) *
        (1 + s * Real.exp (p + 2 * δ)) ^ J.card := by
    rw [integral_patternField]
    refine (expectation_le_free β (unit e) h r (fun y => (norm_eq_of_mem_sphere (σ y)).le)
      (continuous_finsetProd _ fun x _ => continuous_const.add (continuous_const.mul (hG x)))
      fun η => Finset.prod_nonneg fun x _ =>
        add_nonneg zero_le_one (mul_nonneg hs.le (h0 x η))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← integral_patternField]
    refine prod_one_add_le _ J hG hs.le fun T hT => ?_
    rw [integral_patternField]
    have hTA := hT.trans hJ
    exact expectation_prod_le e hz hl (fun x hx => hS x (hTA hx)) (hd T hTA)
      (fun x hx => hg x (hTA hx)) σ
  have hm := sum_mean_le (patternField β (unit e) h Λ fun y => (σ y).val).toMeasure J hG h0 hB hs
    (Real.exp_pos _).le hprod
  simp only [hf] at hm
  have he : (∑ x ∈ A, max 0 (f x - Real.exp p)) = (∑ x ∈ J, f x) - J.card * Real.exp p := by
    rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib,Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · exact max_eq_right (sub_nonneg.mpr hx.le)
    · exact max_eq_left (sub_nonpos.mpr (not_lt.mp hx))
  change (∑ x ∈ A, max 0 (f x - Real.exp p)) ≤ _
  rw [he]
  have hc : (J.card : ℝ) * (Real.exp (p + 2 * δ) + s * ‖F‖^2 - Real.exp p) ≤
      A.card * max 0 (Real.exp (p + 2 * δ) + s * ‖F‖^2 - Real.exp p) :=
    mul_le_mul_of_nonneg (Nat.cast_le.mpr (Finset.card_le_card hJ)) (le_max_right _ _)
      (Nat.cast_nonneg _) (le_max_left _ _)
  linarith only [hm,hc]

theorem isUpper {N : ℕ+} {β h : ℝ} (hd : HasDecoupling N β h)
    {a e : Fin N} (hae : a ≠ e) {r : ℝ} (hr : 0 ≤ r) (hrh : 16*r ≤ h) {S : Finset Site}
    {z l : Profile N} (hw : IsWindow a r S z l) {p : ℝ} (hp : IsLimitGain β e h z l p) :
    IsUpper β (unit e) h (windowTest S z l) (Real.exp p) := by
  intro ε hε
  let B := ‖windowTest S z l‖
  have hE := Real.exp_pos p
  let δ := Real.log (1 + ε / (3 * Real.exp p)) / 2
  have hδ : 0 < δ := div_pos (Real.log_pos (lt_add_of_pos_right 1 (by positivity))) zero_lt_two
  have hδ' : Real.exp (p + 2 * δ) = Real.exp p + ε / 3 := by
    rw [mul_div_cancel₀ _ two_ne_zero,Real.exp_add,Real.exp_log (by positivity)]
    field_simp
  let s := ε / (3 * (B^2 + 1))
  have hs : 0 < s := by positivity
  have hsB : s * B^2 ≤ ε / 3 := by
    have he : ε / 3 = s * (B^2 + 1) := by
      simp only [s]
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hs.le
  obtain ⟨m,hm⟩ := hd a e hae r hr hrh S z l hw δ hδ
  obtain ⟨R,hR⟩ := hp δ hδ
  obtain ⟨q,hq⟩ := (eventually_subset_box S).exists
  let M := max (max R q) ⌈m⌉₊
  have hmono {i j : ℕ} (hij : i ≤ j) : box i ⊆ box j := by
    intro x hx
    rw [box_mem_iff] at hx ⊢
    intro k
    have := hx k
    omega
  let P := packing (box M)
  have hlim := P.ratio.const_mul (248 * |β| / s)
  rw [mul_zero] at hlim
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).exists
  obtain ⟨t,hi,ho⟩ := P.cubes n
  have hcount : (0 : ℝ) < P.count n := Nat.cast_pos.mpr (P.positive n)
  have hdeep {x : Site} (hx : x ∈ positions P n) : move x (box M) ⊆ box (t+1) :=
    (positions_window P n hx).trans (hi ▸ box_succ t)
  have hsub {V : Finset Site} (hV : V ⊆ box M) {x : Site} (hx : x ∈ positions P n) :
      move x V ⊆ box (t+1) := (Finset.map_subset_map.mpr hV).trans (hdeep hx)
  refine ⟨box (t+1),positions P n,?_,fun σ => ?_⟩
  · exact Finset.card_pos.mp ((positions_card P n).symm ▸ P.positive n)
  refine (Upper.excess_le e hw.field_support hw.pin_support hs (δ := δ)
    (fun x hx => hsub (hq.trans (hmono ((le_max_right R q).trans (le_max_left _ _)))) hx)
    (fun T hT => hm _ T fun x hx y hy hxy => ?_)
    (fun x hx => hR _ x (hsub (hmono ((le_max_left R q).trans (le_max_left _ _))) hx))
    σ).trans ?_
  · exact (Nat.le_ceil m).trans ((Nat.cast_le.mpr (le_max_right _ _)).trans
      (positions_separated P n (hT hx) (hT hy) hxy))
  · rw [positions_card,← hi,← ho]
    have h₁ : 248 * |β| * ((P.outer n \ P.inner n).card : ℝ) / s ≤ ε / 3 * P.count n := by
      rw [← div_le_iff₀ hcount]
      refine le_trans (le_of_eq ?_) hn.le
      ring
    have h₂ : max 0 (Real.exp (p + 2 * δ) + s * B^2 - Real.exp p) ≤ 2 * ε / 3 := by
      refine max_le (by positivity) ?_
      rw [hδ']
      linarith
    have h₃ := mul_le_mul_of_nonneg_left h₂ hcount.le
    change _ + _ * max 0 (Real.exp (p + 2 * δ) + s * B^2 - Real.exp p) ≤ _
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end

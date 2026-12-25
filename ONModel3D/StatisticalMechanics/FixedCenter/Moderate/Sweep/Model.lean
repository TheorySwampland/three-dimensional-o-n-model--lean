module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Drive
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Quadratic
import Mathlib.Tactic.Ring

/-! The table of the outer coordinates of a finite spin system with a field along
one hidden axis, moderate.md, section 四. Its law, the conditional magnetizations and the
conditional differences of the two-point functions form valid data for the sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Large.Plane (Visible energy magnet split)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J : E → ℝ} {h s : I → ℝ} {κ : I × Residual a b}
  {φ φ' : Table I (Residual a b) → ℝ}

/-- The law of the table with the conditional readings in the plane. -/
def model (hab : a ≠ b) (u v : E → I) (J : E → ℝ) (h s : I → ℝ) : Data I (Residual a b) where
  law := (Record.law (energy a u v J h (easing a b s))).map (outer a b)
  mag i z := magnet a b u v J h (lift hab z) i
  two i j z := split a b u v J h (lift hab z) i j
  link := link u v J
  field := h
  ease := s

theorem integral_model (hab : a ≠ b) {f : Table I (Residual a b) → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂(model hab u v J h s).law =
      mean (energy a u v J h (easing a b s)) fun σ => f (outer a b σ) := by
  rw [Record.mean_eq_integral]
  exact integral_map (continuous_outer a b).measurable.aemeasurable hf.aestronglyMeasurable

omit [Fintype I] [DecidableEq I] in
private theorem tame_add {f g : Table I (Residual a b) → ℝ} (hf : Tame f) (hg : Tame g) :
    Tame fun z => f z + g z := by
  obtain ⟨K, hK⟩ := hf.bounded
  obtain ⟨M, hM⟩ := hg.bounded
  exact ⟨hf.measurable.add hg.measurable, K + M, fun z hz =>
    (abs_add_le _ _).trans (add_le_add (hK z hz) (hM z hz))⟩

omit [Fintype I] [DecidableEq I] in
private theorem tame_mul {f g : Table I (Residual a b) → ℝ} (hf : Tame f) (hg : Tame g) :
    Tame fun z => f z * g z := by
  obtain ⟨K, hK⟩ := hf.bounded
  obtain ⟨M, hM⟩ := hg.bounded
  exact ⟨hf.measurable.mul hg.measurable, K * M, fun z hz => (abs_mul _ _).trans_le
    (mul_le_mul (hK z hz) (hM z hz) (abs_nonneg _) ((abs_nonneg _).trans (hK z hz)))⟩

omit [DecidableEq I] in
private theorem tame_continuous {f : Table I (Residual a b) → ℝ} (hf : Continuous f) :
    Tame f := by
  have hc : IsCompact (Set.pi Set.univ fun _ : I × Residual a b => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨hf.measurable, K, fun z hz => hK z fun κ _ => abs_le.mp (hz κ)⟩

omit [DecidableEq I] in
private theorem mean_swap {T : Type} [Fintype T] {H : (I → Spin N) → ℝ} (hH : Continuous H)
    {g : T → Table I (Residual a b) → ℝ} {K L : T → (I → Spin N) → ℝ} (hg : ∀ t, Tame (g t))
    (hK : ∀ t, Continuous (K t)) (hL : ∀ t, Continuous (L t))
    (he : ∀ t, mean H (fun σ => g t (outer a b σ) * K t σ) =
      mean H fun σ => g t (outer a b σ) * L t σ) :
    mean H (fun σ => ∑ t, g t (outer a b σ) * K t σ) =
      mean H fun σ => ∑ t, g t (outer a b σ) * L t σ := by
  have := Record.law_probability hH
  simp only [Record.mean_eq_integral] at he ⊢
  rw [integral_finsetSum _ fun t _ => ((calm_outer (hg t)).mul (calm_continuous (hK t))).integrable,
    integral_finsetSum _ fun t _ => ((calm_outer (hg t)).mul (calm_continuous (hL t))).integrable]
  exact Finset.sum_congr rfl fun t _ => he t

omit [Fintype E] in
private theorem collect (m l : I → ℝ) (i : I) (p q d y f r : ℝ) :
    ∑ t : I ⊕ Unit, Sum.elim (fun j => (if j = i then p + q * d else 0) + -(q * y * l j))
        (fun _ => -(q * y * f)) t * Sum.elim m (fun _ => r) t =
      m i * p + q * (m i * d - y * (∑ j, l j * m j + f * r)) := by
  have h1 : ∑ j, -(q * y * l j) * m j = -(q * y) * ∑ j, l j * m j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_mul, Finset.sum_add_distrib,
    h1, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.univ_unique,
    Finset.sum_singleton]
  ring

/-- Replace the coordinates in an integration by parts by their conditional means. -/
theorem integral_swap {hab : a ≠ b} (hs : Smooth κ φ φ') {m m' : I → (I → Spin N) → ℝ}
    {r r' : (I → Spin N) → ℝ} (hm : ∀ y, Continuous (m y)) (hm' : ∀ y, Continuous (m' y))
    (hr : Continuous r) (hr' : Continuous r') (hv : ∀ y, Visible hab (m y)) (hw : Visible hab r)
    (he : ∀ y (g : Table I (Residual a b) → ℝ), Tame g →
      mean (energy a u v J h (easing a b s)) (fun σ => g (outer a b σ) * m y σ) =
        mean (energy a u v J h (easing a b s)) fun σ => g (outer a b σ) * m' y σ)
    (hf : ∀ g : Table I (Residual a b) → ℝ, Tame g →
      mean (energy a u v J h (easing a b s)) (fun σ => g (outer a b σ) * r σ) =
        mean (energy a u v J h (easing a b s)) fun σ => g (outer a b σ) * r' σ)
    (h0 : mean (energy a u v J h (easing a b s)) (fun σ => m' κ.1 σ * φ' (outer a b σ) +
      φ (outer a b σ) * (m' κ.1 σ * slope u v J s κ (outer a b σ) -
        outer a b σ κ * (∑ y, link u v J κ.1 y * m' y σ + h κ.1 * r' σ))) = 0) :
    ∫ z, (m κ.1 (lift hab z) * φ' z + φ z * (m κ.1 (lift hab z) * slope u v J s κ z -
      z κ * (∑ y, link u v J κ.1 y * m y (lift hab z) + h κ.1 * r (lift hab z))))
        ∂(model hab u v J h s).law = 0 := by
  have hl : Continuous (slope (a := a) (b := b) u v J s κ) :=
    (continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_apply (y, κ.2))).sub
      (continuous_const.mul (continuous_apply κ))
  have hML (y : I) : Measurable fun z => m y (lift hab z) :=
    ((hm y).comp (continuous_lift hab)).measurable
  have hR : Measurable fun z => ∑ y, link u v J κ.1 y * m y (lift hab z) +
      h κ.1 * r (lift hab z) :=
    (Finset.measurable_fun_sum _ fun y _ => (hML y).const_mul _).add
      (((hr.comp (continuous_lift hab)).measurable).const_mul _)
  have hQ : Measurable fun z => m κ.1 (lift hab z) * φ' z + φ z * (m κ.1 (lift hab z) *
      slope u v J s κ z - z κ * (∑ y, link u v J κ.1 y * m y (lift hab z) +
        h κ.1 * r (lift hab z))) :=
    ((hML κ.1).mul hs.tame'.measurable).add (hs.tame.measurable.mul
      (((hML κ.1).mul hl.measurable).sub ((measurable_pi_apply κ).mul hR)))
  rw [integral_model hab hQ]
  simp only [visible_lift (hv _), visible_lift hw]
  have hy := tame_mul hs.tame (tame_continuous (continuous_apply κ))
  have hg (t : I ⊕ Unit) : Tame fun z : Table I (Residual a b) => Sum.elim
      (fun j => (if j = κ.1 then φ' z + φ z * slope u v J s κ z else 0) +
        -(φ z * z κ * link u v J κ.1 j)) (fun _ => -(φ z * z κ * h κ.1)) t := by
    have hn (r : ℝ) : Tame fun z : Table I (Residual a b) => -(φ z * z κ * r) := by
      simpa only [mul_neg] using tame_mul hy (tame_continuous (continuous_const (y := -r)))
    rcases t with j | _
    · refine tame_add ?_ (hn _)
      split_ifs
      exacts [tame_add hs.tame' (tame_mul hs.tame (tame_continuous hl)),
        tame_continuous continuous_const]
    · exact hn _
  rw [← h0]
  have hc (n : I → (I → Spin N) → ℝ) (w : (I → Spin N) → ℝ) (σ : I → Spin N) :=
    (collect (fun y => n y σ) (link u v J κ.1) κ.1 (φ' (outer a b σ)) (φ (outer a b σ))
      (slope u v J s κ (outer a b σ)) (outer a b σ κ) (h κ.1) (w σ)).symm
  refine (congrArg (mean _) (funext fun σ => hc m r σ)).trans (Eq.trans ?_
    (congrArg (mean _) (funext fun σ => hc m' r' σ)).symm)
  refine mean_swap (Large.Plane.continuous_energy (continuous_easing a b s)) hg
    (K := fun t σ => Sum.elim (fun y => m y σ) (fun _ => r σ) t)
    (L := fun t σ => Sum.elim (fun y => m' y σ) (fun _ => r' σ) t) ?_ ?_ ?_
  · rintro (y | _)
    exacts [hm y, hr]
  · rintro (y | _)
    exacts [hm' y, hr']
  · rintro (y | _)
    exacts [he y _ (hg (.inl y)), hf _ (hg (.inr ()))]

/-- The spin model gives valid data for the sweep. -/
theorem valid_model (hab : a ≠ b) (hu : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i)
    (hs : ∀ i, 0 ≤ s i) : (model hab u v J h s).Valid where
  probability := by
    have := Record.law_probability (Large.Plane.continuous_energy (a := a) (u := u) (v := v)
      (J := J) (h := h) (continuous_easing a b s))
    exact (Measure.isProbabilityMeasure_map_iff
      (continuous_outer a b).measurable.aemeasurable).mpr this
  cube := by
    have hc : MeasurableSet {z : Table I (Residual a b) | Cube z} := by
      simp only [Cube, Set.ofPred_forall]
      exact MeasurableSet.iInter fun κ => measurableSet_le (measurable_pi_apply κ).abs
        measurable_const
    exact (ae_map_iff (continuous_outer a b).measurable.aemeasurable hc).mpr
      (ae_of_all _ cube_outer)
  link_comm i j := Finset.sum_congr rfl fun e _ => by
    have hp (p q : Prop) [Decidable p] [Decidable q] : (if p then if q then (1 : ℝ) else 0 else 0) =
        if q then if p then 1 else 0 else 0 := by split_ifs <;> rfl
    rw [hp (u e = i), hp (v e = i), add_comm]
  link_self i := Finset.sum_eq_zero fun e _ => by
    by_cases h1 : u e = i
    · have h2 : v e ≠ i := fun h => hu e (h1.trans h.symm)
      simp [h2]
    · simp [h1]
  link_nonneg i j := Finset.sum_nonneg fun e _ => mul_nonneg (hJ e) (by positivity)
  field_nonneg := hh
  ease_nonneg := hs
  measurable_mag i := ((continuous_magnet i).comp (continuous_lift hab)).measurable
  mag_nonneg i z := Large.Plane.magnet_nonneg hJ hh _ i
  mag_le_one i z := magnet_le_one _ i
  measurable_two i j := ((continuous_split i j).comp (continuous_lift hab)).measurable
  two_comm i j z := Large.Plane.split_comm _ i j
  two_nonneg i j z := Large.Plane.split_nonneg hJ hh _ i j
  two_le_one i j z := split_le_one _ i j
  two_le z g := Large.Plane.split_sum_le hJ hh _ g
  parts κ φ φ' hφ := by
    have h1 := integral_swap (u := u) (v := v) (J := J) (h := h) (s := s) (hab := hab) hφ
      (r := fun _ => 1) (r' := fun _ => 1) (fun y => continuous_magnet y)
      (fun y => continuous_axis y a) continuous_const continuous_const (visible_magnet hab)
      (fun _ _ => rfl) (fun y g hg => mean_magnet (visible_easing hab s) (continuous_easing a b s)
        hg y) (fun _ _ => rfl) (mean_first hφ)
    simp only [mul_one] at h1
    exact h1
  partsTwo x κ φ φ' hφ := by
    have hp (y : I) (c : Fin N) := continuous_axis (N := N) y c
    exact integral_swap (u := u) (v := v) (J := J) (h := h) (s := s) (hab := hab) hφ
      (fun y => continuous_split x y)
      (fun y => ((hp x a).mul (hp y a)).sub ((hp x b).mul (hp y b)))
      (continuous_magnet x) (hp x a) (visible_split hab x) (visible_magnet hab x)
      (fun y g hg => mean_split (visible_easing hab s) (continuous_easing a b s) hg x y)
      (fun g hg => mean_magnet (visible_easing hab s) (continuous_easing a b s) hg x)
      (mean_second hab hφ x)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end

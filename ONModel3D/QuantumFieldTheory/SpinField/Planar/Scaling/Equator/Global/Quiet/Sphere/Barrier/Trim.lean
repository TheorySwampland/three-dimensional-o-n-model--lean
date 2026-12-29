module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Trim.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Trim.Transport
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Moment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Trim

/-! The same chosen row controls both the near and far parts of the
transported second moment and the final trimmed polynomial. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical NonGaussian MeasureTheory Filter
open Critical.Interaction (Kernel)
open Stress.Fixed.Construction Stress.Fixed.Gap.Screen
open Stress.Fixed.Gap.Screen.Approximation
open Stress.Fixed.Construction.Response (mesh)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ C ε : ℝ} {n : ℕ → ℕ} {f : ℕ → Site → Site} {w : ℕ → Site → ℝ} {A : ℕ}

private theorem row_mapMoment (h : Row ν z K Δ n) (t : Transport ν z n f w A)
    (d : ℕ) (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ P : Monomial (n j), P.Bound ν d C →
      |(∫ σ, P.mapEval (f j) (w j) σ ∂ν.toMeasure) -
        (∫ σ, P.eval σ ∂ν.toMeasure)| ≤ ε := by
  have ha : 1 ≤ (A:ℝ) := by exact_mod_cast t.pos
  have ha' : 0 < (A:ℝ) := zero_lt_one.trans_le ha
  have hthird : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,hrows⟩ := h.collision (max 18 A) d (mul_pos hC ha') hthird
  obtain ⟨L,hL,hlower⟩ := h.lower
  have hmass := mass_pos hC hL d
  have he' := div_pos hthird hmass
  filter_upwards [hrows,hlower,h.grows.eventually (eventually_gt_atTop 0),t.injective,
    t.inside,t.bound,t.lipschitz,t.separated_all d (div_pos hδ ha') he']
    with j hj hu hj₀ hf hi hw hfLip ht P hp
  let Y := Finset.univ.filter (fun x : Fin P.degree → ↥(shell (n j)) => ¬Spaced (δ/A) x)
  let Z := Finset.univ.filter (Spaced (r := n j) (k := P.degree) (δ/A))
  have hs := hj P.degree hp.degree P.color
  have hnear₁ : |∫ σ, P.mapOn (f j) (w j) Y σ ∂ν.toMeasure| ≤ ε/3 :=
    Transport.integral_near t.pos hthird P hp hs hf
      (fun x hx => Cut.box_subset (Nat.mul_le_mul_right _ (le_max_right _ _)) (hi x hx)) hw hfLip
  have hnear₂ : |∫ σ, P.mapOn id 1 Y σ ∂ν.toMeasure| ≤ ε/3 := by
    refine Transport.integral_near t.pos hthird P hp hs (Set.injOn_id _) ?_ ?_ ?_
    · exact fun _ hx => Cut.box_subset (Nat.mul_le_mul_right _ (le_max_left _ _))
        (Finset.sdiff_subset hx)
    · intro x _
      simpa only [Pi.one_apply,abs_one] using ha
    · exact fun _ _ _ _ => le_mul_of_one_le_left dist_nonneg ha
  have hfar : |(∫ σ, P.mapOn (f j) (w j) Z σ ∂ν.toMeasure) -
      (∫ σ, P.mapOn id 1 Z σ ∂ν.toMeasure)| ≤ ε/3 := by
    rw [P.mapOn_id,P.integral_mapOn,P.integral_sumOn,← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    let b := fun x : Fin P.degree → ↥(shell (n j)) =>
      (∏ i, w j (x i).val) * spinMoment ν P.color (fun i => f j (x i).val) -
        spinMoment ν P.color (fun i => (x i).val)
    exact (total_error hj₀ hC hL he' hu P hp Z b
      (fun x hx => ht _ hp.degree P.color x (Finset.mem_filter.mp hx).2)).trans_eq
        (mul_div_cancel₀ _ hmass.ne')
  rw [← P.mapEval_id,P.split_mapOn (f j) (w j) ν (Spaced (δ/A)),
    P.split_mapOn id 1 ν (Spaced (δ/A))]
  exact Stress.Fixed.Gap.Screen.add_tail hfar hnear₁ hnear₂

private theorem row_map_bound (h : Row ν z K Δ n) (t : Transport ν z n f w A)
    (d : ℕ) (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ P : Poly (n j), P.Bound ν d C →
      (∫ σ, |P.mapEval (f j) (w j) σ|^2 ∂ν.toMeasure) ≤
        (∫ σ, |P.eval σ|^2 ∂ν.toMeasure) + ε := by
  have hp := price_pos d hC
  have he' := div_pos he hp
  filter_upwards [row_mapMoment h t (d+d) hC he'] with j hj P hP
  have hdiff := (compare_square ν he' P hP hj).trans_eq (mul_div_cancel₀ _ hp.ne')
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hdiff)

theorem Row.trimMap_bound (h : Row ν z K Δ n) (t : Transport ν z n f w A)
    (d : ℕ) (hC : 0 < C) (he : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᶠ j in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ P : Poly (n j), P.Bound ν d C →
        (∫ σ, |P.trimMapEval δ (f j) (w j) σ|^2 ∂ν.toMeasure) ≤
          (∫ σ, |P.eval σ|^2 ∂ν.toMeasure) + ε := by
  obtain ⟨B,hB,hb⟩ := poly_bound h.free d hC
  let e := min 1 (ε/2 / (B+ε/2+2))
  have he' : 0 < e := by unfold e; positivity
  have heu : e*(B+ε/2+2) ≤ ε/2 :=
    (le_div_iff₀ (by positivity : 0 < B+ε/2+2)).mp (min_le_right _ _)
  obtain ⟨δ₀,hδ,ht⟩ := h.trimMap_error A d hC he'
  refine ⟨δ₀,hδ,?_⟩
  filter_upwards [h.grows.eventually (eventually_gt_atTop 0),ht,t.injective,t.inside,
    t.bound,t.lipschitz,row_map_bound h t d hC (half_pos he)]
    with j hj hu hi hw hw' hl hm δ hδ' hd P hp
  have h₁ := hm P hp
  have h₂ := hu δ hδ' hd (f j) (w j) hi hw hw' hl P hp
  have h₃ := h₁.trans (add_le_add_left (hb _ hj P hp).1 _)
  refine (Stress.Fixed.Gap.Screen.compare_error ν (P.continuous_mapEval _ _)
    (P.continuous_trimMapEval δ _ _) he' (min_le_left _ _) heu h₃ h₂).trans ?_
  exact (add_le_add_left h₁ (ε/2)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

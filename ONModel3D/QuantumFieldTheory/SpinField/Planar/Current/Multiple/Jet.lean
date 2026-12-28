module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Outer

/-!
# Norms of the derivatives of the exterior vector

The square of a derivative of the exterior vector is a derivative of its
Gram kernel. Both groups move point by point over complex disks, so the
norm loses only a fixed power of the inverse spacing.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace
open Metric Function
open scoped ContDiff Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {κ : Type} [Fintype κ] {δ R : ℝ}

/-- Two exterior groups listed together. -/
private def pairGram (K : Kernel 2) (Δ : ℝ) (l : κ → Fin 2) (v : κ ⊕ κ → Point 2) : ℝ :=
  ⟪outer K Δ l (v ∘ Sum.inl), outer K Δ l (v ∘ Sum.inr)⟫

private def joint : (κ → Point 2) × (κ → Point 2) →L[ℝ] (κ ⊕ κ → Point 2) :=
  ContinuousLinearMap.pi (Sum.elim
    (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))
    (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)))

private def region : Set (κ ⊕ κ → Point 2) :=
  {v | Exterior (v ∘ Sum.inl) ∧ Exterior (v ∘ Sum.inr)}

private theorem region_open : IsOpen (region (κ := κ)) :=
  (exterior_open.preimage (by fun_prop)).inter (exterior_open.preimage (by fun_prop))

private theorem pairGram_smooth (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (l : κ → Fin 2) : ContDiffOn ℝ ∞ (pairGram K Δ l) region := by
  refine ContDiffOn.inner ℝ ?_ ?_
  · exact (outer_smooth hc l).comp (by fun_prop : ContDiff ℝ ∞
      fun v : κ ⊕ κ → Point 2 => v ∘ Sum.inl).contDiffOn fun v hv => hv.1
  · exact (outer_smooth hc l).comp (by fun_prop : ContDiff ℝ ∞
      fun v : κ ⊕ κ → Point 2 => v ∘ Sum.inr).contDiffOn fun v hv => hv.2

private theorem square_jet (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (l : κ → Fin 2) (L : List (κ → Point 2)) {y : κ → Point 2} (hy : Exterior y) :
    ‖along L (outer K Δ l) y‖ ^ 2 =
      along ((double L).map (joint (κ := κ))) (pairGram K Δ l) (joint (y, y)) := by
  have h₁ := along_gram exterior_open (outer_smooth hc l) L (y, y) ⟨hy, hy⟩
  have h₂ := along_affine (joint (κ := κ)) 0 region_open (pairGram_smooth hc l) (double L) (y, y)
    (by rw [add_zero]; exact ⟨hy, hy⟩)
  rw [← real_inner_self_eq_norm_sq]
  refine h₁.symm.trans ?_
  simp only [add_zero] at h₂
  exact h₂

omit [Fintype κ] in
theorem Shell.move {y v : κ → Point 2} (hy : Shell δ R y) (h₂ : ∀ i, 2 ≤ radius (y i))
    {s : ℝ} (hv : ∀ i, radius (v i - y i) ≤ s) (hs : s ≤ 1/2) :
    Shell (δ - 2*s) (R + 1) v := by
  refine ⟨hy.apart.near hv, fun i => ?_, fun i => ?_⟩
  · have h := Fixed.Shell.Plane.radius_sub (y i) (v i)
    rw [← radius_neg (y i - v i), neg_sub] at h
    linarith [hv i, h₂ i]
  · have h := radius_triangle (v i - y i) (y i)
    rw [sub_add_cancel] at h
    linarith [hv i, hy.upper i]

private theorem pairGram_lines [DecidableEq κ] (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) (hR : 2 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (l : κ → Fin 2) (v : κ ⊕ κ → Point 2),
      Shell δ R (v ∘ Sum.inl) → Shell δ R (v ∘ Sum.inr) →
        Lines (pairGram K Δ l) v (δ/(2*R^2)/16) (C * ((δ/(2*R^2))⁻¹) ^ D) := by
  obtain ⟨C, hC, D, hg⟩ := gram_lines (κ := κ) hν hS h hR
  refine ⟨C, hC, D, fun δ hδ h₁ l v ha hb => ?_⟩
  rintro (j | j) d
  · obtain ⟨F, hF, hb', ht⟩ := hg δ hδ h₁ l _ _ hb ha j d
    refine ⟨F, hF, hb', fun t ht' => (ht t ht').trans ?_⟩
    rw [pairGram, real_inner_comm, Sum.update_inl_comp_inl, Sum.update_inl_comp_inr]
    rfl
  · obtain ⟨F, hF, hb', ht⟩ := hg δ hδ h₁ l _ _ ha hb j d
    refine ⟨F, hF, hb', fun t ht' => (ht t ht').trans ?_⟩
    rw [pairGram, Sum.update_inr_comp_inr, Sum.update_inr_comp_inl]
    rfl

/-- Every derivative of the exterior vector has a polynomial cost. -/
theorem outer_derivative (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hR : 2 ≤ R) (L : List (κ → Point 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (l : κ → Fin 2) (y : κ → Point 2),
      Shell δ R y → (∀ i, 2 ≤ radius (y i)) →
        ‖along L (outer K Δ l) y‖ ≤ C * (δ⁻¹) ^ d := by
  classical
  have hc := magneticExtension_conformal hν hS h
  cases isEmpty_or_nonempty κ with
  | inl he =>
    refine ⟨‖along L (outer K Δ fun _ : κ => 0) 0‖, norm_nonneg _, 0, ?_⟩
    intro δ _ _ l y _ _
    rw [Subsingleton.elim l fun _ => 0, Subsingleton.elim y 0, pow_zero, mul_one]
  | inr he =>
    let N := (double L).map (joint (κ := κ))
    obtain ⟨C₁, hC₁, hd⟩ := line_derivative (κ ⊕ κ) N.length
    obtain ⟨C₂, hC₂, D, hl⟩ := pairGram_lines (κ := κ) hν hS h (by linarith : 2 ≤ R + 1)
    let P := (N.map norm).prod
    have hP : 0 ≤ P := List.prod_nonneg fun x hx => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      exact norm_nonneg v
    let q := 4 * (R+1)^2
    have hq : 1 ≤ q := by simp only [q]; nlinarith
    let Q := C₁ * (C₂ * q ^ D + 1) * (16 * q) ^ N.length * P
    have hQ : 0 ≤ Q := by positivity
    refine ⟨Q + 1, by positivity, D + N.length, fun δ hδ h₁ l y hy h₂ => ?_⟩
    have hδ' := (one_le_inv₀ hδ).mpr h₁
    let ε := δ/2/(2*(R+1)^2)
    have hε : 0 < ε := by positivity
    have hεi : ε⁻¹ = q * δ⁻¹ := by
      simp only [ε, q]
      rw [div_div, inv_div, div_eq_mul_inv]
      ring
    have hεs : ε/16 ≤ δ/4 := by
      have : ε ≤ δ/2 := div_le_self (by positivity) (by nlinarith)
      linarith
    have hj := hd (pairGram K Δ l) (joint (y, y)) (ε/16) (C₂ * (ε⁻¹) ^ D + 1) (by positivity)
      (by positivity) fun v hv => by
        have hs (a : κ → Point 2) (ha : ∀ i, radius (a i - y i) ≤ ε/16) : Shell (δ/2) (R+1) a := by
          have hm := hy.move h₂ ha (by linarith)
          exact ⟨hm.apart.mono (by linarith), hm.lower, hm.upper⟩
        have ha := hs (v ∘ Sum.inl) fun i => hv (Sum.inl i)
        have hb := hs (v ∘ Sum.inr) fun i => hv (Sum.inr i)
        have hm : v ∈ region := ⟨ha.exterior (half_pos hδ), hb.exterior (half_pos hδ)⟩
        refine ⟨(pairGram_smooth hc l).contDiffAt (region_open.mem_nhds hm), fun i d => ?_⟩
        obtain ⟨F, hF, hb', ht⟩ := hl (δ/2) (half_pos hδ) (by linarith) l v ha hb i d
        exact ⟨F, hF, fun w hw => (hb' w hw).trans (le_add_of_nonneg_right zero_le_one), ht⟩
    have hm : joint (y, y) ∈ region := ⟨hy.exterior hδ, hy.exterior hδ⟩
    have hn := (along_norm region_open (pairGram_smooth hc l) N hm).trans
      (mul_le_mul_of_nonneg_right hj hP)
    have hsq : ‖along L (outer K Δ l) y‖ ^ 2 ≤ Q * (δ⁻¹) ^ (D + N.length) := by
      rw [square_jet hc l L (hy.exterior hδ)]
      refine (le_abs_self _).trans (hn.trans ?_)
      have hB : C₂ * (ε⁻¹) ^ D + 1 ≤ (C₂ * q ^ D + 1) * (δ⁻¹) ^ D := by
        rw [hεi, mul_pow]
        linarith [one_le_pow₀ (n := D) hδ']
      have hr : ((ε/16)⁻¹) ^ N.length = (16 * q) ^ N.length * (δ⁻¹) ^ N.length := by
        rw [← mul_pow]
        congr 1
        rw [inv_div, div_eq_mul_inv, hεi]
        ring
      calc
        _ ≤ C₁ * ((C₂ * q ^ D + 1) * (δ⁻¹) ^ D) * ((ε/16)⁻¹) ^ N.length * P := by gcongr
        _ = _ := by rw [hr, pow_add]; ring
    have h₃ : ‖along L (outer K Δ l) y‖ ≤ ‖along L (outer K Δ l) y‖ ^ 2 + 1 := by
      nlinarith [sq_nonneg (‖along L (outer K Δ l) y‖ - 1)]
    refine h₃.trans ((add_le_add_left hsq 1).trans ?_)
    linarith [one_le_pow₀ (n := D + N.length) hδ']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end

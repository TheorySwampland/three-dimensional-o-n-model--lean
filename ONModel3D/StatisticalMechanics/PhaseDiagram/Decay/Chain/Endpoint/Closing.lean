module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Close
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Uniform

/-! The third moment with two close marks is at most a multiple of their loss, uniformly in all
points as long as every other distance is bounded below. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (corner)
open Decay.Far (loss loss_nonneg one_le_loss)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_sub radius_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- A word of five labels at points of which only two may be close. -/
theorem close_word (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    {D Λ : ℝ} (hD : 0 < D) {L : ℕ} (hL : 1 ≤ L) (hΛ : Λ + 1 ≤ L)
    (hDL : D ≤ 2 * L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ (a : Fin 5 → Atom) (c : Fin 5 → Space) (m n : Fin 5),
      m ≠ n → (∀ k, (a k).weight ≤ 1) → (∀ k, ∀ x ∈ (a k).region, x = corner R (c k)) →
        (∀ k, ‖c k‖ ≤ Λ) → (∀ k l, k ≠ l → ¬ (k = m ∧ l = n) → ¬ (k = n ∧ l = m) → D ≤ ‖c k - c l‖) →
          |mean i j ν R (List.ofFn a)| ≤ C * closeLoss L R (c m) (c n) := by
  obtain ⟨C₀,hC₀,h1⟩ := word_near h hij (by norm_num : (0:ℝ) ≤ 5/4) 5
  obtain ⟨C₁,R₀,hC₁,h2⟩ := toll_loss h hij hf (hf.regular h hij)
  let E : ℝ := max 1 ((32 * L / D) ^ (5/4 : ℝ))
  have hE : 1 ≤ E := le_max_left _ _
  refine ⟨C₀ * (C₁ * E) ^ 5,by positivity,?_⟩
  obtain ⟨R₁,hR₁⟩ := exists_nat_ge (16 / D)
  filter_upwards [eventually_ge_atTop (max (max R₀ R₁) 4)] with R hR a c m n hmn hw hs hc hd
  have hR4 : 4 ≤ R := (le_max_right _ _).trans hR
  have hR1 : 1 ≤ R := by omega
  have hR' : (0:ℝ) < R := by exact_mod_cast hR1
  have hR4' : (4:ℝ) ≤ R := by exact_mod_cast hR4
  have hDR : 16 ≤ D * R := by
    have h3 : 16 / D ≤ (R:ℝ) := hR₁.trans (by
      exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hR)
    rwa [div_le_iff₀' hD] at h3
  have hR0 : R₀ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  let r := max 1 (radius (corner R (c m) - corner R (c n)))
  let e := min (⌊D / 4 * R⌋₊) (4 * (L * R))
  have he1 : 1 ≤ e := le_min (Nat.le_floor (by push_cast; linarith)) (by nlinarith)
  have he2 : (e:ℝ) ≤ D / 4 * R := (Nat.cast_le.mpr (min_le_left _ _)).trans
    (Nat.floor_le (by positivity))
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr2 : r ≤ 4 * (L * R) := by
    refine max_le (by nlinarith) ?_
    have h4 : (radius (corner R (c m) - corner R (c n)) : ℝ) ≤ (2 * Λ + 1) * R + 4 :=
      close_radius hR1 (by linarith [norm_sub_le (c m) (c n),hc m,hc n])
    have h5 : (radius (corner R (c m) - corner R (c n)) : ℝ) ≤ ((4 * (L * R) : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast h5
  have gap {p q : Space} (hpq : D ≤ ‖p - q‖) : e ≤ radius (corner R p - corner R q) := by
    have h4 : D / 4 * R ≤ dist (corner R p) (corner R q) := dist_lower hR1 (by
      have h5 := Tensor.norm_corner_le hR1 p
      have h6 := Tensor.norm_corner_le hR1 q
      have h7 : 2 / (R:ℝ) ≤ D / 8 := by
        rw [div_le_iff₀ hR']
        linarith
      have h8 : ‖p - q‖ ≤ ‖Tensor.point R (corner R p) - Tensor.point R (corner R q)‖ +
          ‖Tensor.point R (corner R p) - p‖ + ‖Tensor.point R (corner R q) - q‖ := by
        calc ‖p - q‖ = ‖(Tensor.point R (corner R p) - Tensor.point R (corner R q)) -
              (Tensor.point R (corner R p) - p) + (Tensor.point R (corner R q) - q)‖ := by
              congr 1; abel
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      linarith)
    rw [← radius_sub] at h4
    exact_mod_cast he2.trans h4
  let d (k : Fin 5) : ℕ := if k = m ∨ k = n then min e r else e
  have hd1 (k : Fin 5) : 1 ≤ d k := by
    simp only [d]
    split_ifs
    · exact le_min he1 hr1
    · exact he1
  have hde (k : Fin 5) : d k ≤ e := by
    simp only [d]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have h3 := h1 R a d hd1 fun k l hkl x hx y hy => by
    rw [hs k x hx,hs l y hy]
    by_cases h4 : k = m ∧ l = n
    · obtain ⟨rfl,rfl⟩ := h4
      simp only [d,true_or,ite_true]
      exact min_le_right _ _
    · by_cases h5 : k = n ∧ l = m
      · obtain ⟨rfl,rfl⟩ := h5
        simp only [d,or_true,ite_true]
        rw [Growth.radius_comm]
        exact min_le_right _ _
      · exact (hde k).trans (le_max_of_le_right (gap (hd k l hkl h4 h5)))
  have hle : loss (L * R) e ≤ E := by
    refine le_trans ?_ (le_max_right _ _)
    have he0 : (0:ℝ) < e := by exact_mod_cast he1
    rw [loss]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [div_le_div_iff₀ he0 hD]
    have h4 : D / 8 * R ≤ e := by
      rw [Nat.cast_min]
      refine le_min (by linarith [Nat.lt_floor_add_one (D / 4 * R)]) ?_
      push_cast
      nlinarith
    push_cast
    nlinarith
  set v := loss (L * R) r
  have hv : 1 ≤ v := one_le_loss hr1 (by omega)
  have hmin : loss (L * R) (min e r) ≤ E * v := by
    rcases min_choice e r with h4 | h4 <;> rw [h4]
    · exact hle.trans (le_mul_of_one_le_right (by linarith) hv)
    · exact le_mul_of_one_le_left (by linarith) hE
  have h5 (k : Fin 5) : (a k).weight * (toll i j ν (5/4) (a k).isDouble (d k) /
      unit i j ν R (a k).isDouble) ≤ C₁ * E * ((if k = m then v else 1) * if k = n then v else 1) := by
    have h6 := h2 L R (d k) (a k).isDouble hL hR0 (hd1 k) ((hde k).trans (min_le_right _ _))
    have h7 : loss (L * R) (d k) ≤ E * ((if k = m then v else 1) * if k = n then v else 1) := by
      by_cases hk : k = m
      · subst hk
        simp only [d,true_or,ite_true,hmn,ite_false,mul_one]
        exact hmin
      · by_cases hk' : k = n
        · subst hk'
          simp only [d,or_true,ite_true,hk,ite_false,one_mul]
          exact hmin
        · simp only [d,hk,hk',or_self,ite_false,mul_one]
          exact hle
    have h8 : 0 ≤ C₁ * loss (L * R) (d k) := mul_nonneg hC₁.le (loss_nonneg _ _)
    have p := Growth.profile h hij
    have h9 : 0 ≤ toll i j ν (5/4) (a k).isDouble (d k) / unit i j ν R (a k).isDouble := by
      refine div_nonneg ?_ ?_
      · unfold toll
        split_ifs
        · exact (p.envelope_pos (hd1 k)).le
        · exact Real.sqrt_nonneg _
      · unfold unit
        split_ifs
        · exact (p.double_pos R).le
        · exact Real.sqrt_nonneg _
    calc _ ≤ 1 * (C₁ * loss (L * R) (d k)) := mul_le_mul (hw k) h6 h9 zero_le_one
      _ ≤ _ := by
          rw [one_mul,mul_assoc]
          gcongr
  have p := Growth.profile h hij
  refine h3.trans ?_
  calc _ ≤ C₀ * ∏ k : Fin 5, C₁ * E * ((if k = m then v else 1) * if k = n then v else 1) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun k _ => mul_nonneg
          (Atom.weight_nonneg _) (div_nonneg ?_ ?_)) fun k _ => h5 k) hC₀.le
        · unfold toll
          split_ifs
          · exact (p.envelope_pos (hd1 k)).le
          · exact Real.sqrt_nonneg _
        · unfold unit
          split_ifs
          · exact (p.double_pos R).le
          · exact Real.sqrt_nonneg _
    _ = C₀ * ((C₁ * E) ^ 5 * (v * v)) := by
        simp only [Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true,Finset.prod_const,
          Finset.card_univ,Fintype.card_fin]
        ring
    _ = _ := by
        rw [closeLoss]
        change C₀ * ((C₁ * E) ^ 5 * (v * v)) = C₀ * (C₁ * E) ^ 5 * v ^ 2
        ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end

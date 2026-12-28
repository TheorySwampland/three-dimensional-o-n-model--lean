module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Test

/-!
# A bounded function of several cubes seen from outside

Replace the cubes one by one. After each step the coefficients are
functions of the remaining cubes. The result is a finite sum of products
of functions of one cube, and the number of terms does not depend on the
radius, on the centers or on the function.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open Critical NonGaussian MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r m : ℕ}

/-- The net for one cube controls every frozen function. -/
theorem exists_defect {N : ℕ} {X : Fin N → Observable} {δ : ℝ} {x : Site} {F : Observable}
    (hx : ∀ f : Observable, IsCube f r → ∃ j,
      ∫ σ, veil r (fun τ => f τ - X j τ) σ ^ 2 ∂(freeLaw (box (4 * r))).toMeasure ≤ δ)
    (hF : IsUnit F) (ω : SpinConfiguration 2) : ∃ j, defect x r F (X j) ω ≤ δ := by
  obtain ⟨j, hj⟩ := hx (slice x r F ω) (slice_cube hF ω)
  exact ⟨j, hj⟩

/-- Finite sums with constant coefficients, for any number of cubes. -/
theorem finite_sums (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) (m : ℕ) :
    ∀ {ε : ℝ}, 0 < ε → ∃ N : ℕ, ∀ᶠ r : ℕ in atTop, ∀ p : Fin m → Site, Spread p r →
      ∀ F : Observable, IsUnit F → DependsOn F (inside p r) →
        ∃ (c : Fin N → ℝ) (Y : Fin N → Fin m → Observable), (∀ s, |c s| ≤ 1) ∧
          (∀ s i, IsCube (Y s i) r) ∧ ∀ Z : Observable, IsTest ν Z → DependsOn Z (beyond p r) →
            |∫ σ, Z σ * (F σ - ∑ s, c s * boxWord p (Y s) σ) ∂ν.toMeasure| ≤
              ε * √(∫ σ, Z σ ^ 2 ∂ν.toMeasure) := by
  induction m with
  | zero =>
    intro ε hε
    refine ⟨1, .of_forall fun r p _ F hF hd => ?_⟩
    refine ⟨fun _ => F (exterior 0), fun _ => Fin.elim0, fun _ => hF.bound _,
      fun _ i => i.elim0, fun Z _ _ => ?_⟩
    have hc (σ : SpinConfiguration 2) : F σ = F (exterior 0) := hd fun u ⟨i, _⟩ => i.elim0
    have hz (σ : SpinConfiguration 2) :
        F σ - ∑ _s : Fin 1, F (exterior 0) * boxWord p (fun i => i.elim0) σ = 0 := by
      simp [boxWord, hc σ]
    simp only [hz, mul_zero, integral_zero, abs_zero]
    positivity
  | succ m ih =>
    intro ε hε
    obtain ⟨K, hK, hk⟩ := outer_law hν ht
    obtain ⟨δ, hδ, hKδ⟩ : ∃ δ : ℝ, 0 < δ ∧ K * δ = (ε / 2) ^ 2 :=
      ⟨(ε / 2) ^ 2 / K, by positivity, mul_div_cancel₀ _ hK.ne'⟩
    obtain ⟨N, hN⟩ := cube_net ht hδ
    let ε' := ε / (2 * (N + 1))
    have hε' : 0 < ε' := by positivity
    obtain ⟨M, hM⟩ := ih hε'
    refine ⟨N * M, ?_⟩
    filter_upwards [hk, hN, hM, eventually_gt_atTop 0] with r hk hN hM hr p hp F hF hd
    obtain ⟨out, hl⟩ := hk (p 0)
    obtain ⟨X, hX, hx⟩ := hN
    have hq : Spread (Fin.tail p) r := fun i j hij =>
      hp i.succ j.succ fun h => hij (Fin.succ_injective m h)
    rw [site_split] at hd
    have hfar := spread_far hp hr
    have hn (ω : SpinConfiguration 2) : ∃ j, defect (p 0) r F (X j) ω ≤ δ :=
      exists_defect hx hF ω
    let A (j : Fin N) : Observable := part (p 0) r F X δ j
    have hA (j : Fin N) : IsUnit (A j) :=
      part_unit hF.measurable (fun i => (hX i).unit.measurable) δ j
    choose c Y hc hY hz using fun j => hM (Fin.tail p) hq (A j) (hA j) (part_dep hd X δ j)
    let e := finProdFinEquiv (m := N) (n := M)
    have hW (s : Fin (N * M)) (i : Fin (m + 1)) : IsCube ((Fin.cons (X (e.symm s).1)
        (Y (e.symm s).1 (e.symm s).2) : Fin (m + 1) → Observable) i) r := by
      induction i using Fin.cases with
      | zero => exact hX (e.symm s).1
      | succ i => exact hY (e.symm s).1 (e.symm s).2 i
    refine ⟨fun s => c (e.symm s).1 (e.symm s).2,
      fun s => Fin.cons (X (e.symm s).1) (Y (e.symm s).1 (e.symm s).2),
      fun s => hc (e.symm s).1 (e.symm s).2, hW, fun Z hZ hZd => ?_⟩
    let T := √(∫ σ, Z σ ^ 2 ∂ν.toMeasure)
    let B : Observable := fun σ => F σ - replaced (p 0) r F X δ σ
    let R (j : Fin N) : Observable := fun σ =>
      A j σ - ∑ k, c j k * boxWord (Fin.tail p) (Y j k) σ
    let U (j : Fin N) : Observable := fun σ => X j (shift (p 0) σ)
    have hU (j : Fin N) : IsUnit (U j) :=
      ⟨(hX j).unit.measurable.comp (continuous_shift _).measurable, fun σ => (hX j).unit.bound _⟩
    have hB : IsBoundedObservable B := bounded_sub hF.bounded
      (bounded_sum _ fun j => (hU j).bounded.mul (hA j).bounded)
    have hR (j : Fin N) : IsBoundedObservable (R j) := bounded_sub (hA j).bounded
      (bounded_sum _ fun k => (word_bounded _ (hY j k)).smul (c j k))
    have hdec (σ : SpinConfiguration 2) :
        F σ - ∑ s, c (e.symm s).1 (e.symm s).2 *
          boxWord p (Fin.cons (X (e.symm s).1) (Y (e.symm s).1 (e.symm s).2)) σ =
            B σ + ∑ j, U j σ * R j σ := by
      have h₁ := e.symm.sum_comp fun s : Fin N × Fin M => c s.1 s.2 *
        boxWord p (Fin.cons (X s.1) (Y s.1 s.2)) σ
      rw [h₁, Fintype.sum_prod_type]
      simp only [word_cons, B, U, R, A, replaced, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      have h₂ (j : Fin N) (k : Fin M) : c j k * (X j (shift (p 0) σ) *
          boxWord (Fin.tail p) (Y j k) σ) = X j (shift (p 0) σ) *
            (c j k * boxWord (Fin.tail p) (Y j k) σ) := by ring
      simp only [h₂]
      ring
    have h₁ : |∫ σ, Z σ * B σ ∂ν.toMeasure| ≤ ε / 2 * T := by
      let Λ := move (p 0) (box (2 * r - 1))
      let G := gibbsAverage Λ B
      have hG : IsBoundedObservable G := hB.gibbsAverage Λ
      have hGt : IsTest ν G := ⟨hG.1, by
        have := (hG.mul hG).integrable ν
        exact this.congr (.of_forall fun σ => (sq (G σ)).symm)⟩
      have hav : ∫ σ, G σ * Z σ ∂ν.toMeasure = ∫ σ, B σ * Z σ ∂ν.toMeasure :=
        average_mul (state_preserved hν Λ) hB hZ.measurable hZ.integrable (hZd.mono fun u hu hm => by
          obtain ⟨v, hv, hvu⟩ := Finset.mem_map.mp hm
          change p 0 + v = u at hvu
          exact hu 0 (by rwa [← hvu, add_sub_cancel_left]))
      have hsq : ∫ σ, G σ ^ 2 ∂ν.toMeasure ≤ (ε / 2) ^ 2 := by
        have h₂ (σ : SpinConfiguration 2) : G σ = error (p 0) r F X δ (shift (p 0) σ, σ) :=
          average_error hF hX hd (fun u hu h => hfar hu (box_mono (by omega) h)) hn σ
        simp only [h₂]
        exact (error_square hr hF hX hd hfar hn hK hl).trans_eq hKδ
      have h₃ := pairing_sqrt hGt hZ
      rw [hav] at h₃
      have h₄ : ∫ σ, Z σ * B σ ∂ν.toMeasure = ∫ σ, B σ * Z σ ∂ν.toMeasure :=
        integral_congr_ae (.of_forall fun σ => mul_comm _ _)
      rw [h₄]
      refine h₃.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have h₂ (j : Fin N) : |∫ σ, Z σ * (U j σ * R j σ) ∂ν.toMeasure| ≤ ε' * T := by
      obtain ⟨hZU, hle⟩ := hZ.mul (hU j)
      have hdep : DependsOn (fun σ => Z σ * U j σ) (beyond (Fin.tail p) r) := by
        intro σ τ h
        refine congrArg₂ (· * ·) (hZd fun u hu => h u fun i => hu i.succ) ?_
        refine (hX j).dep fun v hv => ?_
        refine h (p 0 + v) (spread_beyond hp hr ?_)
        change p 0 + v - p 0 ∈ box r
        rwa [add_sub_cancel_left]
      have h₃ := hz j _ hZU hdep
      have h₄ : ∫ σ, Z σ * (U j σ * R j σ) ∂ν.toMeasure =
          ∫ σ, Z σ * U j σ * R j σ ∂ν.toMeasure :=
        integral_congr_ae (.of_forall fun σ => (mul_assoc _ _ _).symm)
      rw [h₄]
      exact h₃.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hε'.le)
    simp only [hdec, mul_add, Finset.mul_sum]
    have hUR (j : Fin N) : IsBoundedObservable fun σ => U j σ * R j σ := (hU j).bounded.mul (hR j)
    rw [integral_add (hZ.mul_integrable hB)
      (integrable_finsetSum _ fun j _ => hZ.mul_integrable (hUR j)),
      integral_finsetSum _ fun j _ => hZ.mul_integrable (hUR j)]
    have hT : 0 ≤ T := Real.sqrt_nonneg _
    have hsum : |∑ j, ∫ σ, Z σ * (U j σ * R j σ) ∂ν.toMeasure| ≤ N * (ε' * T) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h₂ j).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN' : (N : ℝ) * ε' ≤ ε / 2 := by
      simp only [ε']
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have h₅ := mul_le_mul_of_nonneg_right hN' hT
    refine (abs_add_le _ _).trans ((add_le_add h₁ hsum).trans ?_)
    change ε / 2 * T + N * (ε' * T) ≤ ε * T
    linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end

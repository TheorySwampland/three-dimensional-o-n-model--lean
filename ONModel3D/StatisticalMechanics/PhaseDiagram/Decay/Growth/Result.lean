module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Triple
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Exchange

/-! The results of twoplane/envelope.md (1), (6) and twoplane/regular.md (2) for every
boundary state, with the exchange of labels inserted, and the two statements on
qualified radii used by tensor/apply.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

/-- The reflected estimates of a boundary state. -/
theorem reflected_estimate (h : BoundaryState β ν) (hij : i ≠ j) : Reflected i j ν :=
  reflect h hij (Product.exchange hij h)

/-- Both axial values at a record are comparable with those at its fixed multiples. -/
theorem record_comparable (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (C₀ : ℝ) (Λ : ℕ) :
    ∃ (K : ℝ) (R₀ : ℕ), 1 ≤ K ∧ 1 ≤ R₀ ∧
      ∀ R : ℕ, R₀ ≤ R → IsRecord (double i j ν) ρ C₀ R → ∀ t : ℕ, R ≤ Λ * t → t ≤ Λ * R →
        axial i j ν t ≤ K * axial i j ν R ∧ axial i j ν R ≤ K * axial i j ν t ∧
        double i j ν t ≤ K * double i j ν R ∧ double i j ν R ≤ K * double i j ν t :=
  comparable (Product.exchange hij h) (reflected_estimate h hij) (profile h hij) hρ C₀ Λ

/-- One factor for every label of a table, with the smoothed amplitude for the doubles. -/
theorem table_separated (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I O : Type} [DecidableEq I] [DecidableEq O] (x : I → Site) (y : O → Site)
        (d : I → ℕ) (f : O → ℕ), (∀ k, 1 ≤ d k) →
        (∀ k l, k ≠ l → d k ≤ max 1 (radius (x k - x l))) →
        (∀ k o, d k ≤ max 1 (radius (y o - x k))) →
        (∀ o k, f o ≤ max 1 (radius (y o - x k))) →
        (∀ o o', o ≠ o' → f o ≤ max 1 (radius (y o - y o'))) →
        ∀ (X Y : Finset I) (P Q : Finset O), Disjoint X Y → Disjoint P Q →
          X.card + Y.card + P.card + Q.card ≤ n →
          table i j ν (doubled x y X P) (doubled x y Y Q) ≤
            C * (∏ k ∈ X ∪ Y, envelope i j ν ρ (d k)) * ∏ o ∈ P ∪ Q, √(axial i j ν (f o / 4)) :=
  separated (Product.exchange hij h) (reflected_estimate h hij) (profile h hij) hρ n

/-- The three-point function at a record, summed over the ends in a fixed shell. -/
theorem triple_average (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (C₀ : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∃ L : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℕ, ∀ R : ℕ,
      R₀ ≤ R → IsRecord (double i j ν) ρ C₀ R →
        c * (R:ℝ) ^ 6 * axial i j ν R * double i j ν R ≤
          ∑ u ∈ Tensor.shell a L R, ∑ v ∈ Tensor.shell a L R, triple i j ν 0 u v :=
  triple_lower h hij (Product.exchange hij h) hρ hρ' C₀

theorem tensor_average (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (C₀ : ℝ) :
    Tensor.Average i j ν ρ C₀ := by
  obtain ⟨a,ha,L,c,hc,R₀,hR⟩ := triple_average h hij hρ hρ' C₀
  refine ⟨a,c,L,ha,hc,eventually_atTop.mpr ⟨R₀,fun R h₁ h₂ => ?_⟩⟩
  rw [Finset.sum_product]
  exact (hR R h₁ h₂).trans' (le_of_eq (by ring))

theorem tensor_separated (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (C₀ : ℝ) :
    Tensor.Separated i j ν ρ C₀ := by
  have p := profile h hij
  intro a ha
  obtain ⟨C,hC,h₁⟩ := six_bound (Product.exchange hij h) (reflected_estimate h hij) p hρ
  let a' := min a 1
  have ha' : 0 < a' := lt_min ha one_pos
  obtain ⟨Λ,hΛ⟩ := exists_nat_ge (32 / a')
  have hΛ₀ : 0 < Λ := by
    have : (0:ℝ) < Λ := (by positivity : 0 < 32 / a').trans_le hΛ
    exact_mod_cast this
  obtain ⟨K,R₀,hK,hR₀,h₂⟩ := record_comparable h hij hρ C₀ Λ
  refine ⟨C * (((Λ:ℝ) ^ ρ * C₀) ^ 2 * K),eventually_atTop.mpr ⟨max R₀ Λ,
    fun R hR hrec y u v hy hu hv hyu hyv huv => ?_⟩⟩
  have hR₁ : R₀ ≤ R := (le_max_left _ _).trans hR
  have hRΛ : (32:ℝ) ≤ a' * R := by
    have : (Λ:ℝ) ≤ R := by exact_mod_cast (le_max_right _ _).trans hR
    have := (div_le_iff₀ ha').mp (hΛ.trans this)
    linarith
  let d := ⌊a' * R⌋₊
  have hd₁ : 32 ≤ d := Nat.le_floor (by exact_mod_cast hRΛ)
  have hd₂ : a' * R ≤ 2 * d := by
    have h₃ := Nat.lt_floor_add_one (a' * R)
    have h₄ : (32:ℝ) ≤ d := by exact_mod_cast hd₁
    change a' * R < d + 1 at h₃
    linarith
  have hdR : d ≤ R := by
    have : (d:ℝ) ≤ R := (Nat.floor_le (by positivity)).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) (min_le_right _ _))
    exact_mod_cast this
  have hfar {z : Site} (hz : a * R ≤ radius z) : d ≤ radius z := by
    refine Nat.floor_le_of_le (le_trans ?_ hz)
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  have hΛd : (R:ℝ) ≤ Λ * (d / 4 : ℕ) := by
    have h₃ : (d:ℝ) ≤ 8 * (d / 4 : ℕ) := by exact_mod_cast (by omega : d ≤ 8 * (d / 4))
    have h₄ : 32 ≤ Λ * a' := (div_le_iff₀ ha').mp hΛ
    have h₅ : a' * R ≤ 16 * (d / 4 : ℕ) := by linarith
    have h₆ : (0:ℝ) ≤ (d / 4 : ℕ) := Nat.cast_nonneg _
    have h₇ : a' * R ≤ a' * (Λ * (d / 4 : ℕ)) := by nlinarith
    exact le_of_mul_le_mul_left h₇ ha'
  have hC₀ := record_constant p (hR₀.trans hR₁) hrec
  have hb := p.double_pos R
  have hE := envelope_record (Λ := Λ) hρ (by omega : 1 ≤ d) hdR (hΛd.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_le_self d 4) (Nat.cast_nonneg _))) hrec
  have hg := (h₂ R hR₁ hrec (d / 4) (by exact_mod_cast hΛd)
    (((Nat.div_le_self _ _).trans hdR).trans (Nat.le_mul_of_pos_left _ hΛ₀))).1
  have ht := h₁ 0 y v u d (by omega) (by rw [zero_sub,radius_neg]; exact hfar hy)
    (by rw [sub_zero]; exact hfar hv) (by rw [radius_comm]; exact hfar hyv)
    (by rw [sub_zero]; exact hfar hu) (by rw [radius_comm]; exact hfar hyu)
    (by rw [radius_comm]; exact hfar huv)
  have hp (a b : Site) : ({a,a,b} : Multiset Site) = {b,a,a} := by
    change ({a,a} : Multiset Site) + {b} = {b} + {a,a}
    exact add_comm _ _
  rw [hp 0 v,hp y u]
  refine ht.trans ?_
  have hE₀ := (p.envelope_pos (ρ := ρ) (by omega : 1 ≤ d)).le
  calc C * (envelope i j ν ρ d ^ 2 * axial i j ν (d / 4))
      ≤ C * (((Λ:ℝ) ^ ρ * (C₀ * double i j ν R)) ^ 2 * (K * axial i j ν R)) := by
        gcongr
        exact (p.pos _).le
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end

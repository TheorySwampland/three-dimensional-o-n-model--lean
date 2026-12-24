module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Core
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Predict

/-! One choice of the three half periods for which both the curvature and
the prediction of the alternating table are controlled on the average over
all positions of a cube, center/frequency.md, lines 64–110. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Filter PhaseDiagram
open Angle (core cube inner innerVector innerTable cubeForm prediction)
open Fold (alternating period)
open scoped Matrix

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {m d l k₀ : ℕ}

theorem exists_periods (hβ : 0 ≤ β) (hl : 0 < l) (hlk : 8 * l ≤ k₀) (hw : width m d + 1 ≤ l^2)
    (hd : 2 * d ≤ m) {Q : Matrix ↥(inner m d) ↥(inner m d) ℝ} (hQ : Q.PosSemidef)
    (hb : ∀ v, v ⬝ᵥ (Q *ᵥ v) ≤ β * (v ⬝ᵥ v)) :
    ∃ L ∈ Finset.Ico l (2*l), ∃ L' ∈ Finset.Ico l (2*l), ∃ K ∈ Finset.Ico k₀ (2*k₀),
      ∀ P, 0 < P → period L L' K ∣ P →
        average P (fun x => innerVector (alternating L L' K) m d x ⬝ᵥ
          (Q *ᵥ innerVector (alternating L L' K) m d x)) ≤
            7890075648 * k₀ * l^2 * (1 + Real.log (2*l)) * Q.trace +
              32 * β * (width m d)^3 * (l / k₀) := by
  classical
  obtain ⟨B,hB⟩ := exists_factor hQ
  have hk : 0 < k₀ := by omega
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have hk' : (0:ℝ) < k₀ := Nat.cast_pos.mpr hk
  let H (ω : ℕ × ℕ × ℕ) : ℝ := ∑ q, ∑ r, harvest l k₀ (width m d) (start r m d) (begins r m d) d
    (pull r m d (slice (B q) r)) ω.1 ω.2.1 ω.2.2
  let Ω := Finset.Ico l (2*l) ×ˢ (Finset.Ico l (2*l) ×ˢ Finset.Ico k₀ (2*k₀))
  have hΛ : 0 ≤ 1 + Real.log (2*l) := by
    have : (1:ℝ) ≤ 2 * l := by
      have : (1:ℝ) ≤ l := by exact_mod_cast hl
      linarith
    linarith [Real.log_nonneg this]
  let D : ℝ := 1972518912 * k₀ * l^2 * (1 + Real.log (2*l)) * Q.trace
  have hsum : ∑ ω ∈ Ω, H ω ≤ ∑ _ω ∈ Ω, D := by
    have h1 : ∑ ω ∈ Ω, H ω = ∑ q, ∑ r, ∑ L ∈ Finset.Ico l (2*l), ∑ L' ∈ Finset.Ico l (2*l),
        ∑ K ∈ Finset.Ico k₀ (2*k₀), harvest l k₀ (width m d) (start r m d) (begins r m d) d
          (pull r m d (slice (B q) r)) L L' K := by
      simp only [H,Ω]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [Finset.sum_product]
    have h2 (q) (r : Bool) := (sum_harvest (l := l) (k := k₀) hl hk (by omega) hw (start r m d)
      (begins r m d) d (pull r m d (slice (B q) r)))
    simp only [boxEnergy_pull hd] at h2
    rw [h1]
    refine (Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => h2 q r).trans ?_
    simp only [← Finset.mul_sum]
    have h3 : ∑ q, ∑ r, ∑ y ∈ core m d, slice (B q) r y^2 ≤ Q.trace := by
      rw [hB,factor_trace]
      exact Finset.sum_le_sum fun q _ => slice_energy (B q)
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    simp only [Ω,D,Finset.card_product,Nat.card_Ico]
    rw [show 2*l - l = l by omega,show 2*k₀ - k₀ = k₀ by omega]
    push_cast
    ring
  have hne : Ω.Nonempty := ⟨(l,l,k₀),by simp only [Ω,Finset.mem_product,Finset.mem_Ico]; omega⟩
  obtain ⟨⟨L,L',K⟩,hω,hle⟩ := Finset.exists_le_of_sum_le hne hsum
  obtain ⟨hL,hr⟩ := Finset.mem_product.mp hω
  obtain ⟨hL',hK⟩ := Finset.mem_product.mp hr
  refine ⟨L,hL,L',hL',K,hK,fun P hP0 hP => ?_⟩
  have h1 : l ≤ L ∧ L < 2*l := Finset.mem_Ico.mp hL
  have h2 : l ≤ L' ∧ L' < 2*l := Finset.mem_Ico.mp hL'
  have h3 : k₀ ≤ K ∧ K < 2*k₀ := Finset.mem_Ico.mp hK
  have i1 : NeZero L := ⟨by omega⟩
  have i2 : NeZero L' := ⟨by omega⟩
  have i3 : NeZero K := ⟨by omega⟩
  have h4 := average_prediction_le (l := l) (k₀ := k₀) hβ hB hb hP0 hP hd h1.2.le h2.2.le h3.2.le
    (by omega : 4 * L ≤ K)
  refine h4.trans (add_le_add ?_ ?_)
  · refine (mul_le_mul_of_nonneg_left hle (by norm_num)).trans_eq ?_
    simp only [D]
    ring
  · have h5 : (L:ℝ) / K ≤ 2 * l / k₀ :=
      div_le_div₀ (by positivity) (by exact_mod_cast h1.2.le) hk' (by exact_mod_cast h3.1)
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
    ring

theorem innerTable_eq_view (L L' K : ℕ) (x : Site) :
    innerTable (alternating L L' K) m d x = view (core m d) L L' K x := by
  classical
  ext ⟨y,k⟩
  have h1 : innerTable (alternating L L' K) m d x (y,k) =
      if (y,k) ∈ inner m d then alternating L L' K (x + y,k) else 0 := rfl
  rw [h1,view,Finsupp.add_apply,lift_apply,lift_apply,window_apply,window_apply]
  by_cases hy : y ∈ core m d
  · have hm : (y,k) ∈ inner m d := Angle.mem_inner.mpr hy
    rw [ite_eq_left hm]
    simp only [hy,ite_true]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · simp [part]
    · simp [part]
    · simp [Fold.alternating_two]
  · have hm : (y,k) ∉ inner m d := fun h => hy (Angle.mem_inner.mp h)
    rw [ite_eq_right hm]
    simp [hy]

theorem average_eq_sum {P : ℕ} [NeZero P] (F : Site → ℝ) :
    ((P:ℝ)^3)⁻¹ * ∑ θ : Fin 3 → ZMod P, F (Angle.lift P θ) = average P F := by
  rw [average,div_eq_inv_mul]
  congr 1
  refine Finset.sum_nbij' (fun θ => Angle.lift P θ) (fun x k => ((x k : ℤ) : ZMod P))
    (fun θ _ => ?_) (fun _ _ => Finset.mem_univ _) (fun θ _ => ?_) (fun x hx => ?_) fun _ _ => rfl
  · refine Angle.mem_cube.mpr fun k => ⟨Int.natCast_nonneg _,?_⟩
    exact Int.ofNat_lt.mpr (ZMod.val_lt (θ k))
  · funext k
    change ((((θ k).val : ℕ) : ℤ) : ZMod P) = θ k
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  · funext k
    have h := Angle.mem_cube.mp hx k
    change ((((x k : ℤ) : ZMod P).val : ℕ) : ℤ) = x k
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt h.1 h.2

/-- The averaged form of the angle integration for the chosen table. -/
theorem average_cubeForm {P L L' K : ℕ} (h : i ≠ j) (hd : 1 ≤ d) :
    average P (cubeForm N β h m d hd (alternating L L' K)) = ((m:ℝ)^3)⁻¹ *
      (average P (fun x => form β i j (view (core m d) L L' K x) (view (core m d) L L' K x)) +
        average P (fun x => innerVector (alternating L L' K) m d x ⬝ᵥ
          (prediction N β h m d hd *ᵥ innerVector (alternating L L' K) m d x))) := by
  rw [← average_add,← average_mul]
  congr 1
  funext x
  rw [cubeForm,innerTable_eq_view,form_self]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end

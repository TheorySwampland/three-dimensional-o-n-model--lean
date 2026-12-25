module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Mark

/-! The open chain between the two inner cubes at a qualified radius, normalized by
the ordinary axial value, satisfies the moment bounds of twoplane/regular.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_sub radius_le)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

theorem load (h : BoundaryState β ν) (hij : i ≠ j) (e : Exchange i j ν) (hρ : 0 ≤ ρ) (C₀ : ℝ)
    {M k : ℕ} (hM : 8 ≤ M) (hk : 1 ≤ k) (m : ℕ) :
    ∃ (A U Z : ℝ) (R₀ : ℕ), 1 ≤ A ∧ 0 < U ∧ 0 < Z ∧ 1024 * M ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
      IsRecord (double i j ν) ρ C₀ R →
      Chain.Separated i j ν m ρ
        (cube 0 (R / (M * (8 * k))) ∪ cube (axis R) (R / (M * (8 * k)))) (2 * R)
        (cube (axis (R + R / M)) (R / (M * (8 * k))) ×ˢ
          cube (axis (R / M)) (R / (M * (8 * k))))
        (fun _ => ((((2 * (R / (M * (8 * k))) + 1) ^ 3 : ℕ) : ℝ) ^ 2 * (A * axial i j ν R))⁻¹)
        (U * double i j ν R) Z := by
  have p := profile h hij
  have q := reflect h hij e
  obtain ⟨A,R₁,hA,-,h₁⟩ := comparable e q p hρ C₀ (320 * M)
  obtain ⟨C,hC,h₂⟩ := mark_bound e q p hρ m
  have hb₁ := p.double_pos 1
  let Λ : ℝ := ((320 * M : ℕ) : ℝ)
  have hΛ : 1 ≤ Λ := by unfold Λ; exact_mod_cast (by omega : 1 ≤ 320 * M)
  let U := max 1 (max (Λ ^ ρ * C₀) (C₀ / double i j ν 1))
  let Z := max 1 C
  have hU : 0 < U := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨A,U,Z,max (1024 * M) R₁,hA,hU,lt_of_lt_of_le one_pos (le_max_left _ _),le_max_left _ _,
    fun R hR hrec => ?_⟩
  have hs := size (k := k) hM ((le_max_left _ _).trans hR)
  have hr := h₁ R ((le_max_right _ _).trans hR) hrec
  have ha₁ := hs.far
  have ha₂ := hs.small
  have ha₃ := hs.large
  have ha₄ := hs.ratio
  generalize R / (M * (8 * k)) = δ at *
  generalize R / M = a at *
  have hδ : 8 * δ ≤ a := (Nat.mul_le_mul_right _ (by omega : 8 ≤ 8 * k)).trans ha₂
  have hg := p.pos R
  have hb := p.double_pos R
  have hC₀ := record_constant p (by omega) hrec
  have hR₀ : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hval (t : ℕ) (ht : a / 256 ≤ t) (hu : t ≤ R) := (hr t
    (ha₄.trans (Nat.mul_le_mul_left _ ht)) (hu.trans (Nat.le_mul_of_pos_left _ (by omega)))).1
  have mid {z : Site} (hz : a ≤ 4 * radius z) : charge i j 1 ν z ≤ A * axial i j ν R :=
    (p.axis_le z).trans ((p.anti (min_le_left _ _)).trans (hval (min (radius z) R)
      (by omega) (min_le_right _ _)))
  let n : ℝ := (((2 * δ + 1) ^ 3 : ℕ) : ℝ)
  have hn : 0 < n := by unfold n; positivity
  let κ := (n ^ 2 * (A * axial i j ν R))⁻¹
  have hκ : 0 < κ := by positivity
  have hcard : ((cube (axis (R + a)) δ ×ˢ cube (axis a) δ).card : ℝ) = n ^ 2 := by
    rw [Finset.card_product,card_cube,card_cube,Nat.cast_mul,sq]
  have hκn : n ^ 2 * (κ * (A * axial i j ν R)) = 1 := by
    unfold κ; field_simp
  have ends {p : Site × Site} (hp : p ∈ cube (axis (R + a)) δ ×ˢ cube (axis a) δ) :
      a ≤ 4 * radius (p.1 - p.2) := by
    obtain ⟨hv,hu⟩ := Finset.mem_product.mp hp
    obtain ⟨-,-,l,-⟩ := shift_radius (t := R) (by rw [axis_add,add_comm])
      (mem_cube.mp hu) (mem_cube.mp hv)
    omega
  have outer {z : Site} (hz : z ∈ cube 0 δ ∪ cube (axis R) δ) {p : Site × Site}
      (hp : p ∈ cube (axis (R + a)) δ ×ˢ cube (axis a) δ) :
      a / 4 ≤ radius (p.1 - z) ∧ a / 4 ≤ radius (p.2 - z) := by
    obtain ⟨hv,hu⟩ := Finset.mem_product.mp hp
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨-,-,l₁,-⟩ := shift_radius (t := R + a) (zero_add _).symm (mem_cube.mp hz) (mem_cube.mp hv)
      obtain ⟨-,-,l₂,-⟩ := shift_radius (t := a) (zero_add _).symm (mem_cube.mp hz) (mem_cube.mp hu)
      omega
    · obtain ⟨-,-,l₁,-⟩ := shift_radius (t := a) (axis_add R a) (mem_cube.mp hz) (mem_cube.mp hv)
      obtain ⟨-,-,l₂,-⟩ := shift_radius (t := R - a)
        (by rw [← axis_add]; congr 1; omega : axis R = axis a + axis (R - a))
        (mem_cube.mp hu) (mem_cube.mp hz)
      rw [radius_comm z] at l₂
      omega
  refine ⟨by omega,?_,fun _ => hκ.le,by positivity,lt_of_lt_of_le one_pos (le_max_left _ _),?_,?_,?_⟩
  · intro z hz
    rw [← radius_le]
    rcases Finset.mem_union.mp hz with hz | hz
    · have := mem_cube.mp hz
      rw [sub_zero] at this
      omega
    · have h₃ := mem_cube.mp hz
      have h₄ := radius_add (z - axis R) (axis R)
      rw [sub_add_cancel,radius_axis] at h₄
      omega
  · refine (Finset.sum_le_card_nsmul _ _ (κ * (A * axial i j ν R)) fun p' hp' => ?_).trans_eq ?_
    · refine mul_le_mul_of_nonneg_left ?_ hκ.le
      rw [p.one]
      exact mid (by rw [radius_comm]; exact ends hp')
    · rw [nsmul_eq_mul,hcard,hκn]
  · refine one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ ?_)
    have h₃ := (Profile.envelope_floor (i := i) (j := j) (ν := ν) (ρ := ρ) (by omega : 1 ≤ R)).trans
      (mul_le_mul_of_nonneg_left ((record_iff (by omega)).mp hrec) (by positivity))
    have h₄ : (R:ℝ) ^ ρ ≤ ((2 * R : ℕ) : ℝ) ^ ρ :=
      Real.rpow_le_rpow hR₀.le (by push_cast; linarith) hρ
    have h₅ : C₀ / double i j ν 1 ≤ U := (le_max_right _ _).trans (le_max_right _ _)
    calc (1:ℝ) ≤ (R:ℝ) ^ ρ * (C₀ * double i j ν R) / double i j ν 1 := by
          rwa [one_le_div hb₁]
      _ = (R:ℝ) ^ ρ * (C₀ / double i j ν 1 * double i j ν R) := by ring
      _ ≤ _ := by gcongr
  · intro l hl hu X Y hXY _ hS hsep
    have hl₀ : (0:ℝ) < l := by exact_mod_cast hl
    have hd : 1 ≤ min l (a / 4) := by omega
    have hE : envelope i j ν ρ (min l (a / 4)) ≤
        ((2 * R : ℕ) : ℝ) ^ ρ * (U * double i j ν R) * (l:ℝ) ^ (-ρ) := by
      have h₃ := envelope_record (Λ := Λ * (((2 * R : ℕ) : ℝ) / l)) hρ hd (by omega) (by
        have hq : (1:ℝ) ≤ ((2 * R : ℕ) : ℝ) / l := by
          rw [one_le_div hl₀]; exact_mod_cast hu
        rcases min_cases l (a / 4) with ⟨hm,-⟩ | ⟨hm,-⟩
        · rw [hm,mul_assoc,div_mul_cancel₀ _ hl₀.ne']
          push_cast
          nlinarith
        · rw [hm]
          have h₄ : (R:ℝ) ≤ Λ * ((a / 4 : ℕ) : ℝ) := by
            unfold Λ
            exact_mod_cast ha₄.trans (Nat.mul_le_mul_left _ (by omega))
          refine h₄.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ?_ hq)
            (Nat.cast_nonneg _))
          linarith) hrec
      refine h₃.trans ?_
      have h₅ : Λ ^ ρ * C₀ ≤ U := (le_max_left _ _).trans (le_max_right _ _)
      rw [Real.mul_rpow (by linarith) (by positivity),Real.div_rpow (by positivity) hl₀.le,
        Real.rpow_neg hl₀.le]
      calc _ = ((2 * R : ℕ) : ℝ) ^ ρ * ((Λ ^ ρ * C₀) * double i j ν R) * ((l:ℝ) ^ ρ)⁻¹ := by ring
        _ ≤ _ := by gcongr
    have hpow := pow_le_pow_left₀ (p.envelope_pos hd).le hE m
    refine (Finset.sum_le_card_nsmul _ _ (κ * (C * ((((2 * R : ℕ) : ℝ) ^ ρ *
      (U * double i j ν R) * (l:ℝ) ^ (-ρ)) ^ m * (A * axial i j ν R)))) fun p' hp' => ?_).trans ?_
    · refine mul_le_mul_of_nonneg_left ?_ hκ.le
      refine (h₂ X Y p'.1 p'.2 l (a / 4) hl (by omega) hXY hsep
        (fun z hz => outer (hS z hz) hp') (by have := ends hp'; omega)).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul hpow (hval _ (by omega) (by omega))
        (p.pos _).le (by positivity)) hC.le
    · rw [nsmul_eq_mul,hcard]
      calc _ = C * ((((2 * R : ℕ) : ℝ) ^ ρ * (U * double i j ν R) * (l:ℝ) ^ (-ρ)) ^ m) *
            (n ^ 2 * (κ * (A * axial i j ν R))) := by ring
        _ = C * ((((2 * R : ℕ) : ℝ) ^ ρ * (U * double i j ν R) * (l:ℝ) ^ (-ρ)) ^ m) := by
            rw [hκn,mul_one]
        _ ≤ Z * ((((2 * R : ℕ) : ℝ) ^ ρ * (U * double i j ν R) * (l:ℝ) ^ (-ρ)) ^ m) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = _ := by rw [mul_pow (((2 * R : ℕ) : ℝ) ^ ρ * (U * double i j ν R))]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end

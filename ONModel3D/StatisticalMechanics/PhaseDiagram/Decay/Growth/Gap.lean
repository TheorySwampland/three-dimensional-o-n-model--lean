module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Corner

/-! The difference of the exchanged six-point functions on the four cubes of
twoplane/regular.md, uniformly over all qualified radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

/-- The amplitude at a record is positive, so its constant is at least one. -/
theorem record_constant (p : Profile i j ν) {C₀ : ℝ} {R : ℕ} (hR : 1 ≤ R)
    (h : IsRecord (double i j ν) ρ C₀ R) : 1 ≤ C₀ := by
  have hb := p.double_pos R
  have := h R hR le_rfl
  rw [div_self (by exact_mod_cast (by omega : R ≠ 0)),Real.one_rpow,mul_one] at this
  exact le_of_mul_le_mul_right (by linarith) hb

/-- The sizes of the cubes: `a` is the short distance, `δ` the half-width. -/
structure Size (M k R a δ : ℕ) : Prop where
  far : 8 * a ≤ R
  small : 8 * k * δ ≤ a
  large : 1024 ≤ a
  ratio : R ≤ 320 * M * (a / 256)

theorem size {M k R : ℕ} (hM : 8 ≤ M) (hR : 1024 * M ≤ R) :
    Size M k R (R / M) (R / (M * (8 * k))) := by
  have hM₀ : 0 < M := by omega
  have ha : 1024 ≤ R / M := (Nat.le_div_iff_mul_le hM₀).mpr hR
  refine ⟨?_,?_,ha,?_⟩
  · exact (Nat.mul_le_mul_right _ hM).trans (Nat.mul_div_le R M)
  · rw [← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _
  · have h₁ : R < M * (R / M) + M := by
      have := Nat.div_add_mod R M
      have := Nat.mod_lt R hM₀
      omega
    generalize R / M = a at *
    have h₂ : a ≤ 256 * (a / 256) + 255 := by omega
    have h₃ : 4 ≤ a / 256 := by omega
    generalize a / 256 = q at *
    have h₄ := Nat.mul_le_mul_left M h₂
    have h₅ := Nat.mul_le_mul_left M h₃
    calc R ≤ M * (256 * q + 255) + M := by omega
      _ = 256 * (M * q) + 64 * (M * 4) := by ring
      _ ≤ 256 * (M * q) + 64 * (M * q) := by omega
      _ = 320 * M * q := by ring

/-- The lower bound for the difference of the two exchanged six-point functions. -/
theorem corner (h : BoundaryState β ν) (hij : i ≠ j) (e : Exchange i j ν) (hρ : 0 ≤ ρ) (C₀ : ℝ) :
    ∃ (M k : ℕ) (A : ℝ) (R₀ : ℕ), 8 ≤ M ∧ 1 ≤ k ∧ 1 ≤ A ∧ 1024 * M ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
      IsRecord (double i j ν) ρ C₀ R →
      ∀ x ∈ cube 0 (R / (M * (8 * k))), ∀ y ∈ cube (axis R) (R / (M * (8 * k))),
      ∀ u ∈ cube (axis (R / M)) (R / (M * (8 * k))),
      ∀ v ∈ cube (axis (R + R / M)) (R / (M * (8 * k))),
        axial i j ν R * double i j ν R ^ 2 - A * double i j ν R *
          (triple i j ν y u x + triple i j ν x v y +
            (triple i j ν y v x + triple i j ν x u y)) ≤
          table i j ν {v,x,x} {u,y,y} - table i j ν {u,x,x} {v,y,y} := by
  have p := profile h hij
  have q := reflect h hij e
  obtain ⟨K₁,R₁,hK₁,-,h₁⟩ := comparable e q p hρ C₀ 4
  let A := K₁ ^ 2
  have hA : 1 ≤ A := one_le_pow₀ hK₁
  have hKA : K₁ ≤ A := le_self_pow₀ hK₁ two_ne_zero
  obtain ⟨m,hm,hd⟩ := q.drop (8 * A)
  let M := 8 * m
  have hM : 8 ≤ M := by unfold M; omega
  obtain ⟨K₂,R₂,hK₂,-,h₂⟩ := comparable e q p hρ C₀ (320 * M)
  obtain ⟨ε₁,hε₁,hn₁⟩ := p.near K₂
  obtain ⟨ε₂,hε₂,hn₂⟩ := p.double_near (K₂ ^ 2)
  obtain ⟨k,hk⟩ := exists_nat_ge (max 1 (max ε₁⁻¹ ε₂⁻¹))
  have hk₁ : 1 ≤ k := by exact_mod_cast (le_max_left _ _).trans hk
  have hk₂ : (k:ℝ)⁻¹ ≤ ε₁ :=
    inv_le_of_inv_le₀ hε₁ (((le_max_left _ _).trans (le_max_right _ _)).trans hk)
  have hk₃ : (k:ℝ)⁻¹ ≤ ε₂ :=
    inv_le_of_inv_le₀ hε₂ (((le_max_right _ _).trans (le_max_right _ _)).trans hk)
  obtain ⟨C,hC,h₆⟩ := six_bound e q p hρ
  let B := max (4 * K₂ ^ 2) (max 1 (C * (((320 * M : ℕ) : ℝ) ^ ρ * C₀) ^ 2 * K₂))
  have hB₁ : 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB₂ : C * (((320 * M : ℕ) : ℝ) ^ ρ * C₀) ^ 2 * K₂ ≤ B :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M,k,4 * A ^ 2 * B,max (1024 * M) (max R₁ R₂),hM,hk₁,?_,le_max_left _ _,
    fun R hR hrec x hx y hy u hu v hv => ?_⟩
  · have : 1 ≤ A ^ 2 := one_le_pow₀ hA
    nlinarith
  have hs := size (k := k) hM ((le_max_left _ _).trans hR)
  have hr₁ := h₁ R (((le_max_left _ _).trans (le_max_right _ _)).trans hR) hrec
  have hr₂ := h₂ R (((le_max_right _ _).trans (le_max_right _ _)).trans hR) hrec
  have hma : m * (R / M) ≤ R := (Nat.mul_le_mul_right _ (by unfold M; omega)).trans
    (Nat.mul_div_le R M)
  have ha₁ := hs.far
  have ha₂ := hs.small
  have ha₃ := hs.large
  have ha₄ := hs.ratio
  have hda := hd (R / M) (by omega)
  generalize R / (M * (8 * k)) = δ at *
  generalize R / M = a at *
  have hδ : 8 * δ ≤ a := (Nat.mul_le_mul_right _ (by omega : 8 ≤ 8 * k)).trans ha₂
  have hsmall {t : ℕ} (ht : a ≤ t) {w : Site} (hw : radius w ≤ 2 * δ) :
      (radius w : ℝ) ≤ (k:ℝ)⁻¹ * t := by
    have hk₀ : (0:ℝ) < k := by exact_mod_cast hk₁
    rw [inv_mul_eq_div,le_div_iff₀ hk₀]
    have : radius w * k ≤ t := by
      calc radius w * k ≤ 2 * δ * k := Nat.mul_le_mul_right _ hw
        _ ≤ 8 * k * δ := by nlinarith
        _ ≤ t := ha₂.trans ht
    exact_mod_cast this
  rw [mem_cube] at hx hy hu hv
  obtain ⟨exy,wxy,lxy,-⟩ := shift_radius (t := R) (zero_add _).symm hx hy
  obtain ⟨exu,wxu,lxu,-⟩ := shift_radius (t := a) (zero_add _).symm hx hu
  obtain ⟨-,-,lxv,-⟩ := shift_radius (t := R + a) (zero_add _).symm hx hv
  obtain ⟨-,-,luv,-⟩ := shift_radius (t := R) (by rw [axis_add,add_comm]) hu hv
  obtain ⟨eyv,wyv,lyv,-⟩ := shift_radius (t := a) (axis_add R a) hy hv
  obtain ⟨-,-,luy,-⟩ := shift_radius (t := R - a)
    (by rw [← axis_add]; congr 1; omega : axis R = axis a + axis (R - a)) hu hy
  have hg := p.pos R
  have hb := p.double_pos R
  have hgA : 0 ≤ (A - K₁) * axial i j ν R := mul_nonneg (sub_nonneg.mpr hKA) hg.le
  have up {z : Site} (hz : R ≤ 4 * radius z) : charge i j 1 ν z ≤ A * axial i j ν R := by
    have := (hr₁ (min (radius z) R) (by omega) (by omega)).1
    exact ((p.axis_le z).trans (p.anti (min_le_left _ _))).trans (this.trans (by linarith))
  have mid {z : Site} (hz : a ≤ 4 * radius z) : charge i j 1 ν z ≤ K₂ * axial i j ν R := by
    have hq : a / 256 ≤ min (radius z) R := by omega
    have := (hr₂ (min (radius z) R) (ha₄.trans (Nat.mul_le_mul_left _ hq))
      ((min_le_right _ _).trans (Nat.le_mul_of_pos_left _ (by omega)))).1
    exact (p.axis_le z).trans ((p.anti (min_le_left _ _)).trans this)
  have hval (t : ℕ) (ht : a / 256 ≤ t) (hu : t ≤ R) := hr₂ t
    (ha₄.trans (Nat.mul_le_mul_left _ ht)) (hu.trans (Nat.le_mul_of_pos_left _ (by omega)))
  have near {w : Site} (hw : radius w ≤ 2 * δ) : 4 * A * axial i j ν R ≤ charge i j 1 ν (axis a + w) := by
    have h₃ := hn₁ a w (by omega) (((hval (a / 256) le_rfl (by omega)).1).trans
      (mul_le_mul_of_nonneg_left (p.anti (by omega)) (by linarith)))
      ((hsmall le_rfl hw).trans (mul_le_mul_of_nonneg_right hk₂ (Nat.cast_nonneg _)))
    have h₄ : 8 * A * axial i j ν R ≤ axial i j ν a :=
      (mul_le_mul_of_nonneg_left (p.anti hma) (by positivity)).trans hda
    linarith
  have hC₀ := record_constant p (by omega) hrec
  have six {x y u v : Site} (h₁ : a ≤ 4 * radius (x - y)) (h₂ : a ≤ 4 * radius (u - x))
      (h₃ : a ≤ 4 * radius (u - y)) (h₄ : a ≤ 4 * radius (v - x)) (h₅ : a ≤ 4 * radius (v - y))
      (h₇ : a ≤ 4 * radius (u - v)) : table i j ν {u,x,x} {v,y,y} ≤
        B * (double i j ν R ^ 2 * axial i j ν R) := by
    refine (h₆ x y u v (a / 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans ?_
    have h₈ := envelope_record (d := a / 4) hρ (Λ := ((320 * M : ℕ) : ℝ)) (by omega) (by omega)
      (by exact_mod_cast ha₄.trans (Nat.mul_le_mul_left _ (by omega))) hrec
    have h₉ := (hval (a / 4 / 4) (by omega) (by omega)).1
    have hE := (p.envelope_pos (ρ := ρ) (by omega : 1 ≤ a / 4)).le
    calc C * (envelope i j ν ρ (a / 4) ^ 2 * axial i j ν (a / 4 / 4))
        ≤ C * ((((320 * M : ℕ) : ℝ) ^ ρ * (C₀ * double i j ν R)) ^ 2 * (K₂ * axial i j ν R)) := by
          gcongr
          exact (p.pos _).le
      _ = (C * (((320 * M : ℕ) : ℝ) ^ ρ * C₀) ^ 2 * K₂) * (double i j ν R ^ 2 * axial i j ν R) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hB₂ (by positivity)
  have cxy := radius_comm x y
  have cxu := radius_comm x u
  have cxv := radius_comm x v
  have cyu := radius_comm y u
  have cyv := radius_comm y v
  have cuv := radius_comm u v
  have hh₂ := hval (R / 256) (by omega) (by omega)
  have gap := e.gap p x y u v (A := A) (B := B) hg hb hA hB₁ (by
      rw [exy]
      exact hn₁ R _ (by omega) hh₂.1 ((hsmall (by omega) wxy).trans
        (mul_le_mul_of_nonneg_right hk₂ (Nat.cast_nonneg _))))
    (up (by omega)) (up (by omega)) (up (by omega)) (up (by omega))
    (by rw [exu]; exact near wxu) (by rw [eyv]; exact near wyv) (by
      rw [exy]
      refine hn₂ R _ (by omega) ?_ ((hsmall (by omega) wxy).trans
        (mul_le_mul_of_nonneg_right hk₃ (Nat.cast_nonneg _)))
      rw [← mul_pow]
      exact pow_le_pow_left₀ (p.double_pos _).le hh₂.2.2.1 2) (by
      have h₃ := (hr₁ (min (radius (y - x)) R) (by omega) (by omega)).2.2.1
      have h₄ : charge i j 2 ν (y - x) ≤ double i j ν (radius (y - x)) ^ 2 := by
        rw [p.double_sq]; exact charge_le_axis h hij two_ne_zero _
      refine h₄.trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (p.double_pos _).le
        ((p.double_anti (min_le_left _ _)).trans h₃) 2)
    (six (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (six (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by
      have hs := e.square_le p x y v u (g := K₂ * axial i j ν R) (by positivity)
        (mid (by omega)) (mid (by omega)) (mid (by omega)) (mid (by omega))
      have h₃ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      rw [Real.sq_sqrt (p.nonneg _ _)] at h₃
      refine h₃.trans ?_
      calc (2 * (K₂ * axial i j ν R)) ^ 2 = 4 * K₂ ^ 2 * axial i j ν R ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact gap

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end

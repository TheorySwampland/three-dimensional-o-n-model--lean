module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Expansion

/-! A direct simplicity argument in the real physical reflection space.
An orthogonal signed ground vector would have two nonzero positive
parts. Any positive heat pairing between them would violate the heat
norm bound on the charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Selection.Threshold
open scoped InnerProductSpace

variable {P : Fiber} {χ : P.Charge} {x y z : P.E}

def evolve (P : Fiber) (n : ℕ) (x : P.E) := ((⇑P.heat)^[n]) x

theorem evolve_succ (P : Fiber) (n : ℕ) (x : P.E) :
    evolve P (n+1) x = P.heat (evolve P n x) :=
  Function.iterate_succ_apply' _ _ _

theorem evolve_sub (P : Fiber) (n : ℕ) (x y : P.E) :
    evolve P n (x-y) = evolve P n x - evolve P n y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [evolve_succ,ih,map_sub,evolve_succ,evolve_succ]

theorem evolve_level {d : ℝ} (hx : x ∈ level P.heat d) (n : ℕ) :
    evolve P n x = (Real.exp (-d))^n • x := by
  induction n with
  | zero => rw [pow_zero,one_smul]; rfl
  | succ n ih =>
    have he : P.heat x = Real.exp (-d) • x := Module.End.mem_eigenspace_iff.mp hx
    rw [evolve_succ,ih,map_smul,he,smul_smul,pow_succ]

theorem evolve_project (hx : P.project χ x = x) (n : ℕ) :
    P.project χ (evolve P n x) = evolve P n x := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [evolve_succ,← P.commute,ih]

theorem evolve_norm (hx : P.project χ x = x) (n : ℕ) :
    ‖evolve P n x‖ ≤ (Real.exp (-(P.bottom χ)))^n * ‖x‖ := by
  induction n with
  | zero => rw [pow_zero,one_mul]; exact le_rfl
  | succ n ih =>
    have h := P.norm_heat χ (evolve P n x)
    rw [evolve_project hx] at h
    rw [evolve_succ,pow_succ',mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)

structure Irreducible (P : Fiber) (χ : P.Charge) : Prop where
  parts : ∀ v, P.project χ v = v → ∃ y z, v = y-z ∧ y ∈ P.positive ∧ z ∈ P.positive ∧
    P.project χ y = y ∧ P.project χ z = z ∧ ⟪z,y⟫_ℝ = 0
  reaches : ∀ y z, y ∈ P.positive → z ∈ P.positive → P.project χ y = y → P.project χ z = z →
    y ≠ 0 → z ≠ 0 → ∃ n, 0 < ⟪evolve P n z,y⟫_ℝ

private theorem no_pairing (hx : y-z ∈ level P.heat (P.bottom χ))
    (hy : P.project χ y = y) (hz : ⟪z,y⟫_ℝ = 0) (n : ℕ) :
    ⟪evolve P n z,y⟫_ℝ ≤ 0 := by
  have he : ⟪evolve P n (y-z),y⟫_ℝ =
      ⟪(Real.exp (-(P.bottom χ)))^n • (y-z),y⟫_ℝ := by rw [evolve_level hx n]
  rw [evolve_sub,inner_sub_left,real_inner_smul_left,inner_sub_left,
    real_inner_self_eq_norm_sq,hz,sub_zero,pow_two] at he
  have hle := (real_inner_le_norm (evolve P n y) y).trans
    (mul_le_mul_of_nonneg_right (evolve_norm hy n) (norm_nonneg _))
  rw [mul_assoc] at hle
  linarith only [he,hle]

private theorem zero_of_positive (hp : x ∈ P.positive) (hx : P.project χ x = x)
    (ho : ⟪x,P.ground χ⟫_ℝ = 0) : x = 0 := by
  by_contra hn
  have h := P.strict χ x hp (by rwa [hx])
  rw [hx,ho] at h
  exact lt_irrefl _ h

theorem Irreducible.orthogonal (h : Irreducible P χ) (hx : P.project χ x = x)
    (he : x ∈ level P.heat (P.bottom χ)) (ho : ⟪x,P.ground χ⟫_ℝ = 0) : x = 0 := by
  obtain ⟨y,z,rfl,hy,hz,hy',hz',hd⟩ := h.parts x hx
  rw [inner_sub_left,sub_eq_zero] at ho
  by_cases h₁ : y = 0
  · rw [h₁,inner_zero_left] at ho
    rw [h₁,zero_of_positive hz hz' ho.symm,sub_zero]
  by_cases h₂ : z = 0
  · rw [h₂,inner_zero_left] at ho
    rw [h₂,zero_of_positive hy hy' ho,sub_zero]
  obtain ⟨n,hn⟩ := h.reaches _ _ hy hz hy' hz' h₁ h₂
  exact (hn.not_ge (no_pairing he hy' hd n)).elim

theorem Irreducible.simple (h : Irreducible P χ) : SimpleBottom P χ := by
  intro v hv hp
  let a := ⟪v,P.ground χ⟫_ℝ
  refine ⟨a,sub_eq_zero.mp (h.orthogonal ?_ ?_ ?_)⟩
  · rw [map_sub,map_smul,hp,P.own]
  · exact (level P.heat _).sub_mem hv ((level P.heat _).smul_mem _ (P.eigen χ))
  · rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,P.unit,
      one_pow,mul_one]
    exact sub_self _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

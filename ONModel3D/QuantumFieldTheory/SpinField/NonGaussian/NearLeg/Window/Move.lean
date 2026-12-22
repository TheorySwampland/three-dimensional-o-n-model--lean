module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Plane

/-! Three independent mirror offsets give a positive fraction of
the outer volume. Each endpoint is counted once for a fixed near site. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open MeasureTheory Bridge
open QFTInfra.LatticeMaximalCorrelation (axisReflection diagonalReflection)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

abbrev Offset (D : ℕ) := Fin 3 → Fin (D/32+1)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i D : ℕ} {v y : Site}

def landing (v : Site) (z : Offset D) : Site :=
  ![v 0 - (z 0).val - (z 1).val - (z 2).val, v 1 - (z 1).val, v 2 - (z 2).val]

theorem offset_bound (z : Offset D) (j : Fin 3) : 32 * ((z j).val:ℤ) ≤ D := by
  have := (z j).isLt
  omega

theorem landing_injective (D : ℕ) (v : Site) :
    Function.Injective (fun z : Offset D => landing v z) := by
  intro z w he
  have h₀ := congrFun he 0
  have h₁ := congrFun he 1
  have h₂ := congrFun he 2
  simp [landing] at h₀ h₁ h₂
  funext j
  fin_cases j <;> apply Fin.ext <;> simp <;> omega

theorem landing_large (hv : Directed D v) (z : Offset D) :
    (D:ℤ) ≤ 2 * landing v z 0 := by
  have h₀ := offset_bound z 0
  have h₁ := offset_bound z 1
  have h₂ := offset_bound z 2
  simp only [landing,Matrix.cons_val_zero,hv.1]
  omega

theorem landing_small (hv : Directed D v) (z : Offset D) : ‖landing v z‖ ≤ (D:ℝ) := by
  rw [← Critical.mem_box_norm,box_mem_iff]
  intro j
  have ht := hv.2 j
  have h₀ := offset_bound z 0
  have h₁ := offset_bound z 1
  have h₂ := offset_bound z 2
  fin_cases j <;> simp [landing] at ht ⊢ <;> omega

theorem landing_outer (hv : Directed D v) (z : Offset D) (hy : Inner i y)
    (hd : 64*(2:ℝ)^i ≤ D) : Outer D (y + landing v z) := by
  have hl : (D:ℝ) ≤ 2 * (landing v z 0:ℝ) := by exact_mod_cast landing_large hv z
  have hn : (D:ℝ) ≤ 2*‖landing v z‖ := by
    linarith only [hl,le_abs_self (landing v z 0:ℝ),abs_coord (landing v z) 0]
  constructor
  · have he := norm_le_norm_sub_add (landing v z) (-y)
    rw [sub_neg_eq_add,add_comm (landing v z),norm_neg] at he
    linarith only [he,hn,hy.2,hd,norm_nonneg y]
  · linarith only [norm_add_le y (landing v z),landing_small hv z,hy.2,hd,norm_nonneg y]

theorem three_steps (hν : IsFreeBoundaryState betaChi ν) (hi : 5 ≤ i)
    (hD : 0 < D) (hd : 64*(2:ℝ)^i ≤ D) (ρ : ℝ) (hy : Inner i y)
    (hv : Directed D v) (z : Offset D) :
    fourPoint ν 0 0 v (-y) ≤ fourPoint ν 0 0 (landing v z) (-y) + 3 * loss ν ρ i D := by
  let a : Site := axisReflection 0 (2*v 0 - (z 0).val) v
  let b : Site := diagonalReflection 0 1 1 (a 0+a 1-(z 1).val) a
  have ha : a 0 = v 0 - (z 0).val := by simp [a,axisReflection]; ring
  have hb : b 0 = a 0 - (z 1).val := by simp [b,diagonalReflection]; ring
  have he : diagonalReflection 0 2 1 (b 0+b 2-(z 2).val) b = landing v z := by
    funext j
    fin_cases j <;> simp [landing,b,a,diagonalReflection,axisReflection] <;> ring
  have h₀ := offset_bound z 0
  have h₁ := offset_bound z 1
  have h₂ := offset_bound z 2
  have hx := hv.1
  have hx₀ := axis_step hν hi hD hd ρ hy (v := v) (by omega)
    (Int.natCast_nonneg _) h₀
  have hx₁ := diagonal_step hν hi hD hd ρ hy (v := a) (j := 1)
    (by decide) (by omega) (by simpa [a,axisReflection] using (hv.2 1).1)
    (Int.natCast_nonneg _) h₁
  have hx₂ := diagonal_step hν hi hD hd ρ hy (v := b) (j := 2)
    (by decide) (by omega) (by simpa [b,a,diagonalReflection,axisReflection] using (hv.2 2).1)
    (Int.natCast_nonneg _) h₂
  rw [he] at hx₂
  change fourPoint ν 0 0 v (-y) ≤ fourPoint ν 0 0 a (-y) + _ at hx₀
  change fourPoint ν 0 0 a (-y) ≤ fourPoint ν 0 0 b (-y) + _ at hx₁
  linarith only [hx₀,hx₁,hx₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Move

/-! Use a three-dimensional family of small offsets. Translating
the marked site by its offset returns each landing site to the
same original endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis

open StatisticalMechanics.PhaseDiagram NonGaussian NonGaussian.NearLeg

private def shift {n : ℕ} (a : Fin 3 → Fin n) : Site :=
  ![4*(n:ℤ) + (a 0).val + (a 1).val + (a 2).val, (a 1).val, (a 2).val]

private theorem injective (n : ℕ) : Function.Injective (@shift n) := by
  intro a b h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  simp [shift] at h₀ h₁ h₂
  funext j
  apply Fin.ext
  fin_cases j <;> simp <;> omega

private theorem inside {n : ℕ} (a : Fin 3 → Fin n) {i : ℕ}
    (hn : 2^i = 32*n) : Inner i (shift a) := by
  have h : (2:ℝ)^i = 32*n := by exact_mod_cast hn
  constructor
  · have he : 4*(n:ℝ) ≤ (shift a 0:ℝ) := by
      have : 4*(n:ℤ) ≤ shift a 0 := by
        change 4*(n:ℤ) ≤ 4*(n:ℤ) + (a 0).val + (a 1).val + (a 2).val
        omega
      exact_mod_cast this
    linarith only [h,he,le_abs_self (shift a 0:ℝ),abs_coord (shift a) 0]
  · have hp : shift a ∈ box (8*n) := by
      rw [Pressure.box_mem_iff]
      intro j
      have h₀ := (a 0).isLt
      have h₁ := (a 1).isLt
      have h₂ := (a 2).isLt
      fin_cases j <;> simp [shift] <;> omega
    refine (Critical.mem_box_norm.mp hp).trans ?_
    push_cast
    linarith only [h]

private theorem offset {n D : ℕ} (hd : 32*(32*n) ≤ D)
    (a : Fin 3 → Fin n) (v : Site) : ∃ z : Offset D, landing v z = v-shift a := by
  let z : Offset D := ![⟨4*n+(a 0).val,by have := (a 0).isLt; omega⟩,
    ⟨(a 1).val,by have := (a 1).isLt; omega⟩, ⟨(a 2).val,by have := (a 2).isLt; omega⟩]
  refine ⟨z,?_⟩
  funext j
  fin_cases j <;> simp [landing, shift, z]
  ring

theorem points {i D : ℕ} (hi : 5 ≤ i) (hd : 64 * (2:ℝ)^i ≤ D) :
    ∃ S : Finset Site, ((2:ℝ)^i)^3 ≤ 32^3 * S.card ∧
      ∀ y ∈ S, Inner i y ∧ ∀ v, ∃ z : Offset D, landing v z = v-y := by
  let n := 2^(i-5)
  have hn : 2^i = 32*n := by
    calc 2^i = 2^(5+(i-5)) := by rw [Nat.add_sub_of_le hi]
      _ = 32*n := by rw [pow_add]; rfl
  have hh : 64 * (2:ℕ)^i ≤ D := by exact_mod_cast hd
  rw [hn] at hh
  refine ⟨Finset.univ.image (@shift n), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (injective _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast (show (2^i)^3 ≤ 32^3 * n^3 by rw [hn,mul_pow])
  · intro y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨inside a hn,offset (by omega) a⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis

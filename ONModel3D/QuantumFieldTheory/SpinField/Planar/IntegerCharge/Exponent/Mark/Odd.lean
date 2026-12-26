module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Setup

/-! The singleton in the odd split singles out the middle mark.
Moving its index into position one gives one of the six prices, even
when two of the three sites agree. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark

open NonGaussian NonGaussian.Bridge MeasureTheory
open StatisticalMechanics.PhaseDiagram XY XY.Current
open Bridge.Occupation Sector Chain.Adaptive

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)

theorem price_continuous (x v : I) (f : Fin 3 → I) : Continuous (price g x v f) :=
  continuous_finsetSum _ fun _ _ => continuous_residual g _ _

theorem price_nonneg (x v : I) (f : Fin 3 → I) (q : I → ℝ) : 0 ≤ price g x v f q :=
  Finset.sum_nonneg fun _ _ => residual_nonneg g q _ _

omit [Fintype I] in
private theorem counts_perm {X Y : List I} (h : X.Perm Y) : counts X = counts Y := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [counts,counts,ih]
  | swap x y w => simp only [counts,add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [Fintype I] in
private theorem place {f : Fin 3 → I} {X Y : List I}
    (hp : (List.ofFn f).Perm (X ++ Y)) (hb : X.length = Y.length + 1) :
    ∃ σ : Equiv.Perm (Fin 3), counts X = double (f (σ 0)) + double (f (σ 2)) ∧
      counts Y = double (f (σ 1)) := by
  have hl := hp.length_eq
  rw [List.length_ofFn,List.length_append] at hl
  obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (show Y.length = 1 by omega)
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp (hp.mem_iff.mpr (List.mem_append_right X List.mem_cons_self))
  let σ := Equiv.swap (1:Fin 3) i
  have hσ : f (σ 1) = y := by rwa [show σ 1 = i from Equiv.swap_apply_left _ _]
  have h : [f (σ 0),f (σ 1),f (σ 2)].Perm (y::X) :=
    (σ.ofFn_comp_perm f).trans (hp.trans List.perm_append_comm)
  have ht := (List.Perm.swap _ _ _).trans h
  rw [hσ] at ht
  refine ⟨σ, ?_, by simp [counts,hσ]⟩
  rw [← counts_perm ht.cons_inv]
  simp [counts]

private theorem split_value (x v : I) (X Y : List I) {q : I → ℝ} (hq : 0 ≤ q) :
    Real.sqrt (q v) * Real.sqrt (q x) * ((X++Y).map q).prod *
      fourier g.charge (g.weaken q) ((Arm.labels X / Arm.labels Y)^2 /
        (evaluation v * evaluation x)) =
    residual g q (counts X) (counts Y + unit x + unit v) := by
  rw [residual_eq,ratePower_add,ratePower_add,counts_product hq,counts_product hq,
    monomial_mul,monomial_mul,charge_unit,charge_unit,charge_counts,charge_counts,
    List.map_append,List.prod_append,div_pow,div_div,
    mul_comm (evaluation v),← mul_assoc (Arm.labels Y ^ 2)]
  simp only [unit,ratePower_single,Function.comp_apply]
  ring

theorem odd (x v : I) (f : Fin 3 → I) (q : I → ℝ) (hq : 0 ≤ q) :
    (∫ s, ∏ i, lapse q (f i) s ∂Marked.law g q v x) ≤ price g x v f q := by
  have h : (∫ s, ((List.ofFn f).map fun y => lapse q y s).prod ∂Marked.law g q v x) ≤
      price g x v f q := by
    refine odd_lapse g hq v x _ (by rw [List.length_ofFn]; decide) (price_nonneg ..)
      fun X Y hp hb => ?_
    obtain ⟨σ,hX,hY⟩ := place hp hb
    rw [split_value g x v X Y hq,hX,hY]
    exact Finset.single_le_sum (f := fun τ : Equiv.Perm (Fin 3) =>
      rest g x v (f (τ 0)) (f (τ 1)) (f (τ 2)) q)
      (fun _ _ => residual_nonneg ..) (Finset.mem_univ σ)
  simpa only [List.map_ofFn,List.prod_ofFn,Function.comp_apply] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark

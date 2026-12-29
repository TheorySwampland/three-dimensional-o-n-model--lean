module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Derivative.Gateaux

/-! After conditioning on all the other letters, a zero-sum direction
annihilates any fixed row at the remaining position. Only differences
of rows enter the absolute mass estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory UniqueCFT.Report QFTInfra.Foundation Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ}

open Finset

private theorem column {κ : ℝ} (v : A → ℝ) (hv : ∑ a, v a = 0) (f : A → Law A)
    (a₀ : A) (hf : ∀ a, ∑ b, |(f a).mass b - (f a₀).mass b| ≤ κ) :
    ∑ b, |∑ a, v a * (f a).mass b| ≤ κ * ∑ a, |v a| := by
  have he (b) : ∑ a, v a * (f a).mass b =
      ∑ a, v a * ((f a).mass b - (f a₀).mass b) := by
    rw [show (fun a => v a * ((f a).mass b - (f a₀).mass b)) =
      fun a => v a * (f a).mass b - v a * (f a₀).mass b from funext fun a => mul_sub _ _ _,
      sum_sub_distrib,← sum_mul,hv,zero_mul,sub_zero]
  simp_rw [he]
  refine (sum_le_sum fun b _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun a _ => ?_
  simp only [abs_mul,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hf a) (abs_nonneg _)).trans_eq (mul_comm _ _)

private theorem one_slot {I : Type} [Fintype I] [DecidableEq I]
    (P : I → Law A) (v : A → ℝ) (hv : ∑ a, v a = 0) (i : I) (K : (I → A) → Law A)
    {κ : ℝ} (hK : ∀ x y, (∀ j, j ≠ i → x j = y j) →
      ∑ b, |(K x).mass b - (K y).mass b| ≤ κ) :
    ∑ b, |∑ x : I → A, ((∏ j ∈ univ.erase i, (P j).mass (x j)) * v (x i)) *
      (K x).mass b| ≤ κ * ∑ a, |v a| := by
  let T := {j : I // j ≠ i}
  let p := Law.array (fun j : T => P j.val)
  let E := Equiv.funSplitAt i A
  let L (y : T → A) (a : A) := K (E.symm (a,y))
  have he (b : A) :
      (∑ x : I → A, ((∏ j ∈ univ.erase i, (P j).mass (x j)) * v (x i)) * (K x).mass b) =
      ∑ y : T → A, p.mass y * ∑ a, v a * (L y a).mass b := by
    simp_rw [mul_sum]
    rw [sum_comm,← Fintype.sum_prod_type (fun z : A × (T → A) =>
      p.mass z.2 * (v z.1 * (L z.2 z.1).mass b))]
    refine Fintype.sum_equiv E _ _ fun x => ?_
    rw [prod_subtype (p := fun j => j ≠ i) _ (by simp),mul_assoc]
    change _ = _ * (_ * (K (E.symm (E x))).mass b)
    rw [E.symm_apply_apply]
    rfl
  simp_rw [he]
  refine (sum_le_sum fun b _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm,← p.mean_const (κ * ∑ a, |v a|)]
  refine sum_le_sum fun y _ => ?_
  simp only [abs_mul,abs_of_pos (p.positive y),← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (column v hv (L y) (Classical.choice (P i).nonempty)
      (fun a => hK _ _ fun j hj => by simp [E,hj])) (p.positive y).le

theorem variation_bound (Δ : ℝ) (K : Channel (width m) A) (W : Reader A)
    (V : Field 2 → A → ℝ) {κ : ℝ} (_hκ : 0 ≤ κ)
    (hK : ∀ (i : ↥K.cell) (x y), (∀ j, j ≠ i → x j = y j) →
      ∑ b, |(K.rule x).mass b - (K.rule y).mass b| ≤ κ)
    (hV : ∀ ω, ∑ b, V ω b = 0) (ω : Field 2) :
    Variation (G Δ K W V) ω ≤ κ * ∑ d : ↥K.cell, Variation V (child Δ m ω d.val) := by
  simp only [Variation,G,LinearMap.coe_mk,AddHom.coe_mk]
  rw [mul_sum]
  refine (sum_le_sum fun b _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun i _ => one_slot (fun j : ↥K.cell => W.law (child Δ m ω j.val))
    (V (child Δ m ω i.val)) (hV _) i K.rule (hK i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end

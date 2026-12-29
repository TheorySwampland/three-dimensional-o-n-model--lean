module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic

/-! A finite family of sign tests controls the absolute sum on a
fixed finite-dimensional space of rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Test

open Finset Module Matrix
open scoped Matrix

def sign (b : Bool) : ℝ := if b then 1 else -1

def Dominates {ι : Type*} [Fintype ι] {k : ℕ}
    (W : Fin k → ι → ℝ) (s : Fin k → ι → Bool) : Prop :=
  ∀ a : Fin k → ℝ,
    let v (i : ι) := ∑ j, a j * W j i
    ∑ i, |v i| ≤ ∑ j, |∑ i, v i * sign (s j i)|

private theorem choose_rows {T : Type*} [Fintype T] [Nonempty T] {k : ℕ} (row : T → Fin k → ℝ) :
    ∃ s : Fin k → T, ∀ t : T, ∀ L : (Fin k → ℝ) →ₗ[ℝ] ℝ,
      |L (row t)| ≤ ∑ j, |L (row (s j))| := by
  classical
  obtain ⟨D,hD,hspan,hind⟩ := exists_linearIndependent ℝ (Set.range row)
  let : Fintype D := ((Set.finite_range row).subset hD).fintype
  let V := Submodule.span ℝ (Set.range row)
  let lift (t : T) : V := ⟨row t, Submodule.subset_span (Set.mem_range_self t)⟩
  have hspan' : Submodule.span ℝ (Set.range ((↑) : D → Fin k → ℝ)) = V := by
    rwa [Subtype.range_coe]
  let basis : Basis D ℝ V := (Basis.span hind).map (LinearEquiv.ofEq _ _ hspan')
  have hentry (d : D) : (basis d : Fin k → ℝ) = d.val := by
    simp only [basis,Basis.map_apply,LinearEquiv.coe_ofEq_apply,Basis.span_apply]
  have hinit (d : D) : ∃ t : T, lift t = basis d := by
    obtain ⟨t,ht⟩ := hD d.property
    exact ⟨t,Subtype.ext (ht.trans (hentry d).symm)⟩
  choose initial hinitial using hinit
  let A (q : D → T) : Matrix D D ℝ := fun i j => basis.equivFun (lift (q i)) j
  have hA : A initial = 1 := by
    ext i j
    simp only [A,hinitial,Basis.equivFun_self,Matrix.one_apply]
  obtain ⟨pick,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (D → T))
    (fun q => |(A q).det|) ⟨initial,Finset.mem_univ _⟩
  let M := A pick
  have hM : M.det ≠ 0 := by
    have hc := hmax initial (Finset.mem_univ _)
    rw [hA,Matrix.det_one,abs_one] at hc
    exact abs_ne_zero.mp (ne_of_gt (zero_lt_one.trans_le hc))
  have hpad : Fintype.card D ≤ Fintype.card (Fin k) := by
    simpa only [Module.finrank_fintype_fun_eq_card] using hind.fintype_card_le_finrank
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hpad
  let s := Function.extend emb pick (fun _ => Classical.choice (inferInstance : Nonempty T))
  have hs (j : D) : s (emb j) = pick j := emb.injective.extend_apply _ _ _
  refine ⟨s,fun t L => ?_⟩
  let c := basis.equivFun (lift t) ᵥ* M⁻¹
  have hmat : c ᵥ* M = basis.equivFun (lift t) := by
    dsimp only [c]
    rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM),Matrix.vecMul_one]
  have hrow : ∑ j, c j • M j = basis.equivFun (lift t) := by
    funext l
    simpa only [Matrix.vecMul,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
      congrFun hmat l
  have hcoeff (j : D) : |c j| ≤ 1 := by
    have hreplace : A (Function.update pick j t) = M.updateRow j (basis.equivFun (lift t)) := by
      ext a b
      change basis.equivFun (lift (Function.update pick j t a)) b =
        Matrix.updateRow M j (basis.equivFun (lift t)) a b
      rw [Matrix.updateRow_apply]
      by_cases h : a = j
      · subst a
        simp
      · simp [h,M,A]
    have hb := hmax (Function.update pick j t) (Finset.mem_univ _)
    rw [hreplace,← hrow,Matrix.det_updateRow_sum,smul_eq_mul,abs_mul] at hb
    exact le_of_mul_le_mul_right (hb.trans_eq (one_mul _).symm) (abs_pos.mpr hM)
  have hsum : ∑ j, c j • lift (pick j) = lift t := by
    apply basis.equivFun.injective
    simpa only [map_sum,map_smul,M,A] using hrow
  have hread : L (row t) = ∑ j, c j * L (row (pick j)) := by
    have hm := congrArg (L.comp V.subtype) hsum
    simpa only [map_sum,map_smul,smul_eq_mul,LinearMap.comp_apply,Submodule.subtype_apply,lift] using hm.symm
  calc
    _ = |∑ j, c j * L (row (pick j))| := by rw [hread]
    _ ≤ ∑ j, |c j * L (row (pick j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |L (row (pick j))| := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hcoeff j)
    _ = ∑ j ∈ Finset.univ.map emb, |L (row (s j))| := by simp only [Finset.sum_map,hs]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)

theorem exists_test {ι : Type*} [Fintype ι] {k : ℕ} (W : Fin k → ι → ℝ) :
    ∃ s : Fin k → ι → Bool, Dominates W s := by
  classical
  let row (t : ι → Bool) (j : Fin k) := ∑ i, W j i * sign (t i)
  obtain ⟨s,hs⟩ := choose_rows row
  refine ⟨s,fun a => ?_⟩
  let v (i : ι) := ∑ j, a j * W j i
  let L : (Fin k → ℝ) →ₗ[ℝ] ℝ := ∑ j, a j • LinearMap.proj j
  have hread (t : ι → Bool) : L (row t) = ∑ i, v i * sign (t i) := by
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,row,v]
    simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  let t (i : ι) : Bool := decide (0 ≤ v i)
  have ht (i) : v i * sign (t i) = |v i| := by
    by_cases hi : 0 ≤ v i
    · simp [t,sign,hi,abs_of_nonneg hi]
    · simp [t,sign,hi,abs_of_neg (lt_of_not_ge hi)]
  have hℓ : |L (row t)| = ∑ i, |v i| := by
    rw [hread]
    simp_rw [ht]
    exact abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have h := hs t L
  rw [hℓ] at h
  simpa only [hread,v] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Test
end

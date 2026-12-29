module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Reciprocal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Increment

/-! Conditioning away from a finite block is estimated by the
posterior of the reciprocal probability of that same block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Reference MeasureTheory Finset Meet Meet.Reading Meet.Reading.Orbit
open LocalTest (cut cut_ae cut_average cut_inner cut_le cut_localize cut_one reciprocal tower
  inner_average conditional_bound local_le difference_inner word_le_one)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {B S T : Finset Site}

private theorem cut_join (hB : B ⊆ S) (y : ↥S → A) (x : ↥B → A)
    (hx : project hB y = x) :
    cut B x ((Hilbert.tests q).word (S \ B) (project sdiff_subset y)) =
      (Hilbert.tests q).word S y := by
  let U := S \ B
  let z := project (show U ⊆ S from sdiff_subset) y
  change cut B x ((Hilbert.tests q).word U z) = _
  rw [← cut_one U z,← cut_one S y]
  apply Lp.ext
  filter_upwards [cut_ae B x (cut U z (Hilbert.tests q).one),
    cut_ae U z (Hilbert.tests q).one,cut_ae S y (Hilbert.tests q).one] with σ h₁ h₂ h₃
  have hmatch : S.restrict σ = y ↔ B.restrict σ = x ∧ U.restrict σ = z := by
    constructor
    · intro h
      exact ⟨(congrArg (project hB) h).trans hx,
        congrArg (project (show U ⊆ S from sdiff_subset)) h⟩
    · rintro ⟨hb,hu⟩
      funext i
      by_cases hi : i.val ∈ B
      · change σ i.val = y i
        exact (congrFun hb ⟨i.val,hi⟩).trans (congrFun hx ⟨i.val,hi⟩).symm
      · exact congrFun hu ⟨i.val,mem_sdiff.mpr ⟨i.property,hi⟩⟩
  rw [h₁,h₂,h₃]
  by_cases hb : B.restrict σ = x <;> by_cases hu : U.restrict σ = z <;> simp [hmatch,hb,hu]

variable [Nonempty A] {b : ℕ} {K : Channel b A} (hk : K.push q = q)

private theorem block_inverse (hB : B ⊆ S) (y : ↥S → A) (x : ↥B → A)
    (hx : project hB y = x) :
    (source hk).average (S \ B) (project sdiff_subset y) ((Hilbert.tests q).word B x) *
      (source hk).average S y (step hk (reciprocal K q B x)) = 1 := by
  let U := S \ B
  let z := project (show U ⊆ S from sdiff_subset) y
  let F := (Hilbert.tests q).word B x
  let G := step hk (reciprocal K q B x)
  change (source hk).average U z F * (source hk).average S y G = 1
  have hjoin : cut B x ((Hilbert.tests q).word U z) = (Hilbert.tests q).word S y :=
    cut_join hB y x hx
  have hpair (g : Hilbert q) : ⟪(Hilbert.tests q).word U z,cut B x g⟫ =
      entries q S y * (source hk).average S y g := by
    rw [← cut_inner,hjoin,inner_average hk]
  have hword := hpair (Hilbert.tests q).one
  rw [cut_one,inner_average hk,Sample.average_one,mul_one] at hword
  have hdis : Disjoint B U := disjoint_left.mpr fun j hj hj' => (mem_sdiff.mp hj').2 hj
  have hG := reciprocal_pair hk hdis x z
  change ⟪(Hilbert.tests q).word U z,cut B x G⟫ = _ at hG
  rw [hpair,inner_average hk,Sample.average_one,mul_one] at hG
  apply mul_left_cancel₀ ((source hk).positive U z).ne'
  rw [← mul_assoc,hword,mul_one]
  exact hG

private theorem inverse_difference {a c u z : ℝ} (ha : |a| ≤ 1) (hc : |c| ≤ 1)
    (hu : a*u = 1) (hz : c*z = 1) : |a-c| ≤ |u-z| := by
  have he : a-c = (a*c)*(z-u) := by
    rw [mul_sub,mul_assoc,mul_comm a c,mul_assoc,hz,hu,mul_one,mul_one]
  rw [he,abs_mul,abs_mul,abs_sub_comm z u]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (abs_nonneg _) ha).trans hc)

theorem block_compare_square (hB : B ⊆ S) (hST : S ⊆ T) (x : ↥B → A) :
    let Q := source hk
    let f := (Hilbert.tests q).word B x
    let g := step hk (reciprocal K q B x)
    ‖Q.localize (T \ B) f - Q.localize (S \ B) f‖^2 ≤
      ‖Q.localize T g - Q.localize S g‖ := by
  intro Q f g
  let hBT := hB.trans hST
  have hTS : S \ B ⊆ T \ B := fun _ hj =>
    mem_sdiff.mpr ⟨hST (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩
  let d := Q.localize (T \ B) f - Q.localize (S \ B) f
  let e := Q.localize T g - Q.localize S g
  have hc : ‖cut B x d‖ ≤ ‖e‖ := by
    refine local_le hk (S := T) ?_ ?_ ?_
    · rw [cut_localize hk hBT]
      change cut B x (Q.localize T d) = cut B x d
      rw [show d = _ from rfl,map_sub,Q.localize_large sdiff_subset,
        Q.localize_large (sdiff_subset.trans hST)]
    · rw [show e = _ from rfl,map_sub,Q.localize_large (Subset.refl T),Q.localize_large hST]
    · intro y
      rw [cut_average hk hBT]
      split
      · rename_i hx
        rw [show d = _ from rfl,show e = _ from rfl,map_sub,map_sub,
          tower hk (show T \ B ⊆ T from sdiff_subset),
          tower hk (show S \ B ⊆ T from sdiff_subset.trans hST),
          tower hk (Subset.refl T),tower hk hST]
        have h₁ := block_inverse hk hBT y x hx
        have h₂ := block_inverse hk hB (project hST y) x
          (show project hB (project hST y) = x from hx)
        exact inverse_difference (conditional_bound hk _ _ _ _) (conditional_bound hk _ _ _ _)
          h₁ h₂
      · rw [abs_zero]
        exact abs_nonneg _
  have hf : cut B x f = f := by
    rw [show f = _ from rfl,LocalTest.cut_word (Subset.refl B)]
    exact ite_eq_left rfl
  calc
    ‖d‖^2 = ⟪f,d⟫ := difference_inner hk hTS f
    _ = ⟪f,cut B x d⟫ := by rw [← cut_inner,hf]
    _ ≤ ‖cut B x d‖ := (real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (word_le_one _ _))
    _ ≤ ‖e‖ := hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end

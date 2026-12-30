module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Test.Clip

/-! A forecast cancels against scores centered on the ring.
Signs are chosen separately in each report cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open scoped Classical Topology

variable {S T : Type} [Fintype S] [Fintype T] {A K Y : Set Site}
    {Z : S → Reading} {R F : S → T → Reading} {V : Reading}
    {g : Patch.Spin → T} {d c M : ℝ}
    [MeasurableSpace T] [MeasurableSingletonClass T]

theorem discrepancy_sum (hg : Measurable g) (hz : Split Z) (hr : ∀ s, Split (R s))
    (hf : ∀ s i, Measurable (F s i)) (hb : ∀ s i σ, |F s i σ| ≤ 1) :
    (∫ σ, discrepancy g Z R F σ ∂vacuum) =
      ∑ s, ((∫ σ, Z s σ * F s (g σ) σ ∂vacuum) -
        ∑ i, ∫ σ, Z s σ * (F s i σ * R s i σ) ∂vacuum) := by
  have ha (s) : Integrable (fun σ => Z s σ * F s (g σ) σ) vacuum := by
    have hm : Measurable (fun p : T × Patch.Spin => F s p.1 p.2) :=
      measurable_from_prod_countable_right (hf s)
    refine .of_bound ((hz.1 s).1.mul (hm.comp
      (hg.prodMk measurable_id))).aestronglyMeasurable 1 (.of_forall fun σ => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb _ _ _)).trans ((hz.1 s).abs _)
  have hc (s i) : Integrable (fun σ => Z s σ * (F s i σ * R s i σ)) vacuum := by
    refine .of_bound ((hz.1 s).1.mul ((hf s i).mul ((hr s).1 i).1)).aestronglyMeasurable 1
      (.of_forall fun σ => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_right
      (abs_nonneg _) (((hr s).1 i).abs _)).trans (hb s i σ))).trans ((hz.1 s).abs σ)
  have hd (s) := integrable_finsetSum Finset.univ fun i _ => hc s i
  unfold discrepancy
  simp_rw [mul_sub,Finset.mul_sum]
  rw [integral_finsetSum _ fun s _ => (ha s).sub' (hd s)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_sub (ha s) (hd s),integral_finsetSum _ fun i _ => hc s i]

theorem Oracle.center (ho : Oracle A K Y Z d) (hz : Split Z) (hg : Measurable g)
    (hy : DependsOn g Y) (hc : 0 < c) (hM : 0 < M) (hv : Valid V) (ha : DependsOn V A)
    (hf : ∀ s i, Measurable (F s i)) (hs : ∀ s i, DependsOn (F s i) A)
    (hb : ∀ s i σ, |F s i σ| ≤ V σ)
    (hu : ∀ s i, ∀ X : Reading, Valid X → DependsOn X K →
      (∫ σ, Z s σ * (F s i σ * X σ) ∂vacuum) = 0) :
    c * ∑ s, |∫ σ, Z s σ * F s (g σ) σ ∂vacuum| ≤
      M*d + 2*(c * ∫ σ, V σ * above M c V σ ∂vacuum) := by
  obtain ⟨R,hr,hr',he⟩ := ho g hg hy
  let v s := ∫ σ, Z s σ * F s (g σ) σ ∂vacuum
  let w s : ℝ := if v s < 0 then -1 else 1
  have hw (s) : |w s| = 1 := by unfold w; split <;> norm_num
  have hw' (s) : w s * v s = |v s| := by
    unfold w
    split
    · rename_i h
      rw [abs_of_neg h,neg_one_mul]
    · rename_i h
      rw [abs_of_nonneg (le_of_not_gt h),one_mul]
  let G s i σ := w s * F s i σ
  have hm (s i) : Measurable (G s i) := measurable_const.mul (hf _ _)
  have hd (s i) : DependsOn (G s i) A := fun _ _ e => congrArg (w s * ·) (hs _ _ e)
  have ht (s i σ) : |G s i σ| ≤ V σ := by
    rw [show G s i σ = w s * F s i σ from rfl,abs_mul,hw,one_mul]
    exact hb _ _ _
  have h₁ := forecast_clip hg hz hr he hc hM hv ha hm hd ht
  have h₂ : (∫ σ, discrepancy g Z R G σ ∂vacuum) = ∑ s, |v s| := by
    rw [discrepancy_sum hg hz hr hm (fun s i σ => (ht s i σ).trans (hv.2 σ).2)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h₃ (i) : (∫ σ, Z s σ * (G s i σ * R s i σ) ∂vacuum) = 0 := by
      simp only [G,mul_assoc,mul_left_comm (Z s _) (w s),integral_const_mul,
        hu _ _ _ ((hr s).1 i) (hr' s i),mul_zero]
    simp_rw [h₃]
    simp only [Finset.sum_const_zero,sub_zero,G,mul_left_comm (Z s _) (w s),integral_const_mul]
    exact hw' s
  rw [h₂,abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end

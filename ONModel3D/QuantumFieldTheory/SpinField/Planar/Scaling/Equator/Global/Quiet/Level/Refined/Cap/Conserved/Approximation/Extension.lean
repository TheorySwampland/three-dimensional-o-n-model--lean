module

public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Tactic.Ring

/-! Extend the graph functional with the sum of two independent costs. The second factor retains its own error constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Approximation

open scoped RealInnerProductSpace

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem extend (T : E →ₗ[ℝ] H) (L : E →ₗ[ℝ] ℝ) {D ε : ℝ}
    (hd : 0 ≤ D) (he : 0 ≤ ε) (h : ∀ v, |L v| ≤ D * (‖T v‖ + ε * ‖v‖)) :
    ∃ J : H × E →ₗ[ℝ] ℝ, (∀ v, J (T v,v) = L v) ∧
      ∀ z : H × E, |J z| ≤ D * (‖z.1‖ + ε * ‖z.2‖) := by
  let B := T.prod (LinearMap.id : E →ₗ[ℝ] E)
  let P : B.range →ₗ[ℝ] ℝ := L.comp ((LinearMap.snd ℝ H E).comp B.range.subtype)
  let N := fun z : H × E => D * (‖z.1‖ + ε * ‖z.2‖)
  have hp : ∀ z : B.range, P z ≤ N z.val := by
    rintro ⟨_,v,rfl⟩
    exact (le_abs_self _).trans (h v)
  obtain ⟨J,hJ,hb⟩ := exists_extension_of_le_sublinear ⟨B.range,P⟩ N
    (fun t ht z => by
      simp only [N,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_of_nonneg ht.le]
      ring)
    (fun x y => by
      simp only [N,Prod.fst_add,Prod.snd_add,← mul_add]
      apply mul_le_mul_of_nonneg_left _ hd
      rw [add_add_add_comm ‖x.1‖]
      exact add_le_add (norm_add_le _ _) ((mul_le_mul_of_nonneg_left
        (norm_add_le _ _) he).trans_eq (mul_add ..))) hp
  refine ⟨J,fun v => hJ (B.rangeRestrict v),fun z => abs_le.mpr ⟨?_,hb z⟩⟩
  have hn := hb (-z)
  rw [map_neg,show N (-z) = N z by simp [N]] at hn
  exact neg_le.mp hn

theorem represent (T : E →ₗ[ℝ] H) (L : E →ₗ[ℝ] ℝ) {D ε : ℝ}
    (hd : 0 ≤ D) (he : 0 ≤ ε) (h : ∀ v, |L v| ≤ D * (‖T v‖ + ε * ‖v‖)) :
    ∃ w : H, ‖w‖ ≤ D ∧ ∀ v, |⟪w,T v⟫ - L v| ≤ D * ε * ‖v‖ := by
  obtain ⟨J,hJ,hb⟩ := extend T L hd he h
  let A := J.comp (LinearMap.inl ℝ H E)
  have ha (x : H) : ‖A x‖ ≤ D * ‖x‖ := by
    rw [Real.norm_eq_abs]
    change |J (x,0)| ≤ _
    simpa only [norm_zero,mul_zero,add_zero] using hb (x,0)
  let V := A.mkContinuous D ha
  let w := (InnerProductSpace.toDual ℝ H).symm V
  refine ⟨w,((InnerProductSpace.toDual ℝ H).symm.norm_map V).trans_le
    (A.mkContinuous_norm_le hd ha),fun v => ?_⟩
  have hh : ⟪w,T v⟫ = J (T v,0) := InnerProductSpace.toDual_symm_apply
  have hv : (T v,0) - (T v,v) = ((0:H),-v) := by simp
  rw [hh,← hJ,← map_sub,hv]
  simpa only [norm_zero,zero_add,norm_neg,mul_assoc] using hb (0,-v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Approximation
end

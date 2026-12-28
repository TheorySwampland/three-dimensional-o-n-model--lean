module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Tag

/-! Extract a physical line before the first encounter with the field.
A common field mark contributes its squared radius on cancellation.
The physical part can have parallel edges and loops. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange

open MeasureTheory NonGaussian Bridge
open Scaling.Thermal.Length
open scoped ENNReal
open StatisticalMechanics.Susceptibility.Average
open Sector
open Trail (Weight Radius Column token stop start cut hold route line)


variable {I E : Type} [DecidableEq I] [Fintype I] [Fintype E] (G : Bridge.Graph I E)
    {f : I → ℝ} (hf : 0 ≤ f) {u : ℝ}

def endAt (f : I → ℝ) (x : I) := route G (fun y => f y / 2) x

def tag (u : ℝ) (p n : Option I → ℕ) : Weight I := cut
  ⟨fun q => tagged (attach G hf) (Source.table q u) p n,
    (continuous_tagged (attach G hf) p n).comp (continuous_pi fun i => by
      cases i
      · exact continuous_const
      · exact continuous_apply _)⟩

omit [DecidableEq I] in
theorem tag_apply (p n : Option I → ℕ) (q : Radius I) :
    tag G hf u p n q = tagged (attach G hf) (Source.table q.val u) p n := rfl

omit [DecidableEq I] in
theorem tag_eq (p n : Option I → ℕ) (q : Radius I) :
    tag G hf u p n q = partition G hf u q * residual (attach G hf) (Source.table q.val u) p n :=
  tagged_eq _ _ _ _

omit [DecidableEq I] in
theorem tag_zero : tag G hf u 0 0 = partition G hf u := by
  ext q
  exact tagged_zero _ _

omit [DecidableEq I] in
theorem tag_comm (p n : Option I → ℕ) : tag G hf u p n = tag G hf u n p := by
  ext q
  rw [tag_eq,tag_eq,residual_comm]

theorem cancel (hu : 0 ≤ u) (p n : Option I → ℕ) :
    tag G hf u (p + token none) (n + token none) = u • tag G hf u p n := by
  ext q
  rw [tag_apply,token,Degree.cancel _ (Source.table_nonneg q.property.1 hu),
    ContinuousMap.smul_apply,smul_eq_mul,tag_apply,mul_comm]
  rfl

theorem extract (hu : 0 ≤ u) (p n : Option I → ℕ) (x : I) :
    tag G hf u (p + token (some x)) n =
      (∑ y, (n (some y):ℝ) • line G x y (tag G hf u p (n - token (some y)))) +
      endAt G f x (tag G hf u (p + token none) n) := by
  let F : Column I := (∑ y, (n (some y):ℝ) • stop y (tag G hf u p (n - token (some y)))) +
    start (fun y => f y / 2) (tag G hf u (p + token none) n)
  let A : Column I := fun y => tag G hf u (p + token (some y)) n
  have hF (y : I) : F y = (n (some y):ℝ) • hold y (tag G hf u p (n - token (some y))) +
      (f y / 2) • hold y (tag G hf u (p + token none) n) := by
    simp [F,Finset.sum_apply,Trail.stop_apply,Trail.start_apply,smul_ite]
  have he : Trail.paths G F = A := by
    rw [Trail.paths_eq]
    funext y
    rw [Pi.add_apply,hF,Trail.step_apply]
    unfold A tag
    simp only [Trail.hold_cut]
    ext q
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.sum_apply,
      smul_eq_mul,Trail.cut_apply,Transfer.hold_apply,ContinuousMap.coe_mk]
    have ht := tagged_step (attach G hf) _ (Source.table_nonneg q.property.1 hu) p n (some y)
    rw [Fintype.sum_option,attach_last,← add_assoc] at ht
    simp only [attach_jump,Source.table_update,Source.table] at ht
    exact ht
  change A x = _
  rw [← he]
  simp only [F,map_add,map_sum,map_smul,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
    Trail.line_apply,endAt,Trail.route_apply]

theorem extract_field (hu : 0 ≤ u) (p n : Option I → ℕ)
    (hn : ∀ y, n (some y) = 0) (x : I) :
    tag G hf u (p + token (some x)) (n + token none) =
      u • endAt G f x (tag G hf u p n) := by
  rw [extract G hf hu,cancel G hf hu,map_smul]
  have he (y : I) : token none (some y) = 0 := Pi.single_eq_of_ne (by simp) _
  simp only [Pi.add_apply,hn,he,
    add_zero,Nat.cast_zero,zero_smul,Finset.sum_const_zero,zero_add]

theorem one_field (hu : 0 ≤ u) (x : I) :
    tag G hf u (token (some x)) (token none) = u • endAt G f x (partition G hf u) := by
  simpa only [zero_add,tag_zero] using extract_field G hf hu 0 0 (fun _ => rfl) x

theorem extract_one (hu : 0 ≤ u) (p : Option I → ℕ) (x y : I) :
    tag G hf u (p + token (some x)) (token (some y)) =
      line G x y (tag G hf u p 0) + endAt G f x (tag G hf u (p + token none) (token (some y))) := by
  rw [extract G hf hu,Finset.sum_eq_single_of_mem y (Finset.mem_univ _) _]
  · rw [tsub_self,token,Pi.single_eq_same,Nat.cast_one,one_smul]
  intro z _ hz
  simp [token,hz]

theorem extract_two (hu : 0 ≤ u) (p : Option I → ℕ) (x y : I) :
    tag G hf u (p + token (some x)) (token (some y) + token (some y)) =
      (2:ℝ) • line G x y (tag G hf u p (token (some y))) +
      endAt G f x (tag G hf u (p + token none) (token (some y) + token (some y))) := by
  rw [extract G hf hu,Finset.sum_eq_single_of_mem y (Finset.mem_univ _) _]
  · rw [add_tsub_cancel_right,Pi.add_apply,token,Pi.single_eq_same]
    norm_num
  intro z _ hz
  simp [token,hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange
end

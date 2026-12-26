module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Meet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Shrink
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Tags

/-! Reflect the displacement together with its center. The concatenated
word then reads exactly the two independently split words in the
reflection form, with unchanged Euclidean weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic

open Filter QFTInfra.Foundation
open Critical.Interaction (radius)
open QFTInfra.OsterwalderSchraderAxiom renaming timeReflection → reflectTime,
  timeReflectionN → reflectTimeN
open scoped Topology

variable {n m : ℕ} {A : Spin} {α : ℝ} {K : Kernel} {u v : Word}

theorem weight_empty (α : ℝ) (e : Config 2 0) : weight α e = 1 := by
  simp [weight]

theorem emit_split (u : Word) (h : Config 2 u.m) (e : Config 2 (u.split h).m) :
    emit (u.split h) e = emit u h := by
  have he (p : Fin 0 → Sign) (x : Config 2 0) : tags p x = 0 := by simp [tags]
  simp only [emit, Word.split, spinWord, he, add_zero, tags_append]

theorem radius_reflection (x : Point 2) : radius (reflectTime 2 x) = radius x := by
  unfold radius
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = 0 <;> simp [reflectTime, hi]

theorem weight_meet (α : ℝ) (h : Config 2 n) (k : Config 2 m) :
    weight α (Fin.append (reflectTimeN 2 h) k) = weight α h * weight α k := by
  unfold weight
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, reflectTimeN, radius_reflection]

private theorem append_shift (x h : Config 2 n) (y k : Config 2 m) :
    Fin.append (reflectTimeN 2 x) y + Fin.append (reflectTimeN 2 h) k =
      Fin.append (reflectTimeN 2 (x+h)) (y+k) := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [Pi.add_apply, Fin.append_left]
    funext j
    by_cases hj : j = 0 <;> simp [reflectTimeN, reflectTime, hj, add_comm]
  · simp only [Pi.add_apply, Fin.append_right]

private theorem reflected_tags (p : Fin n → Sign) (x : Config 2 n) :
    tags (Sign.flip ∘ p) (reflectTimeN 2 x) = reflected (tags p x) := by
  change tags (Sign.flip ∘ p) (reflectTime 2 ∘ x) = _
  rw [tags_flip, tags_move]
  rfl

theorem emit_meet (u v : Word) (h : Config 2 u.m) (k : Config 2 v.m) :
    emit (meetWord u v) (Fin.append (reflectTimeN 2 h) k) =
      reflected (emit u h) + emit v k := by
  simp only [emit, meetWord]
  erw [append_shift u.y h v.y k]
  simp only [tags_append, reflected_tags]
  simp only [reflected, move_add, Prod.swap_add]
  ac_rfl

theorem read_mixed (A : Spin) (α : ℝ) (u v : Word) (h : Config 2 u.m) (k : Config 2 v.m) :
    read A α (meetWord u v) (Fin.append (reflectTimeN 2 h) k) = mixed A α u v h k := by
  unfold read mixed
  erw [weight_meet α h k, emit_meet u v h k, Complex.ofReal_mul]

theorem shrinking_meet (n m : ℕ) :
    Tendsto (fun p : Config 2 n × Config 2 m => Fin.append (reflectTimeN 2 p.1) p.2)
      ((shrinking n) ×ˢ (shrinking m)) (shrinking (n+m)) := by
  have hc : Continuous (reflectTime 2) := by
    apply continuous_pi
    intro i
    by_cases hi : i = 0 <;> simp [reflectTime, hi] <;> fun_prop
  have hz : reflectTime 2 0 = 0 := by funext i; simp [reflectTime]
  exact (shrinking_append n m).comp
    ((shrinking_map _ hc hz reflection_injective n).prodMap tendsto_id)

theorem mixed_limit (hl : PairLimit A α K) (hu : u.Positive) (hv : v.Positive) :
    Tendsto (fun p : Config 2 u.m × Config 2 v.m => mixed A α u v p.1 p.2)
      ((shrinking u.m) ×ˢ (shrinking v.m)) (𝓝 (gram K u v)) := by
  have hm := hl (meetWord u v) (separated_meet hu hv)
  exact (hm.comp (shrinking_meet u.m v.m)).congr' (Eventually.of_forall fun p =>
    read_mixed A α u v p.1 p.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic

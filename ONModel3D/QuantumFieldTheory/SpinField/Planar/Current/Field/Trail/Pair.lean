module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Tag

/-! One or two physical labels of each sign. Two labels at a site are
kept distinct until the choice of the terminal partner has been made.
For two neutral charges the coefficient of the one-line term is four. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open NonGaussian.Bridge StatisticalMechanics.Susceptibility.Average
open Rotor (extend extend_nonneg extend_none)

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

def partition : Weight V := tag R 0 0

omit [DecidableEq V] in
theorem partition_apply (q : Radius V) : partition R q = R.Z q.val := by
  rw [partition,tag_apply,Sector.tagged_zero]
  rfl

omit [DecidableEq V] in
theorem partition_nonneg : 0 ≤ partition R := tag_nonneg R _ _

def endAt (x : V) := route R.base (half R) x

theorem endAt_comm (x y : V) (F : Weight V) : endAt R x (endAt R y F) = endAt R y (endAt R x F) :=
  route_comm R.base (half R) (half R) x y F

theorem line_endAt (x y u : V) (F : Weight V) :
    line R.base x y (endAt R u F) = endAt R u (line R.base x y F) :=
  line_route R.base (half R) x y u F

theorem tag_ghost (p n : Option V → ℕ) :
    tag R (p + token none) (n + token none) = tag R p n := by
  ext q
  rw [tag_apply,token,Degree.cancel _ (extend_nonneg q.property.1),extend_none,mul_one]
  rfl

theorem endAt_tag (p n : Option V → ℕ) (hn : ∀ y, n (some y) = 0) (x : V) :
    endAt R x (tag R p n) = tag R (p + token (some x)) (n + token none) := by
  rw [extract,tag_ghost]
  have he (y : V) : token none (some y) = 0 := Pi.single_eq_of_ne (by simp) _
  simp only [Pi.add_apply,hn,he,
    add_zero,Nat.cast_zero,zero_smul,Finset.sum_const_zero,zero_add]
  rfl

theorem endAt_one (x : V) : endAt R x (partition R) = tag R (token none) (token (some x)) := by
  rw [partition,endAt_tag _ _ _ (fun _ => rfl),zero_add,zero_add,tag_comm]

theorem endAt_two (x : V) :
    endAt R x (endAt R x (partition R)) =
      tag R (token none + token none) (token (some x) + token (some x)) := by
  rw [endAt_one,tag_comm R (token none),endAt_tag,tag_comm]
  intro y
  simp [token]

theorem extract_one (p : Option V → ℕ) (x y : V) :
    tag R (p + token (some x)) (token (some y)) =
      line R.base x y (tag R p 0) + endAt R x (tag R (p + token none) (token (some y))) := by
  rw [extract,Finset.sum_eq_single_of_mem y (Finset.mem_univ _) _]
  · rw [tsub_self,token,Pi.single_eq_same,Nat.cast_one,one_smul]
    rfl
  · intro z _ hz
    simp [token,hz]

theorem extract_two (p : Option V → ℕ) (x y : V) :
    tag R (p + token (some x)) (token (some y) + token (some y)) =
      (2:ℝ) • line R.base x y (tag R p (token (some y))) +
        endAt R x (tag R (p + token none) (token (some y) + token (some y))) := by
  rw [extract,Finset.sum_eq_single_of_mem y (Finset.mem_univ _) _]
  · rw [add_tsub_cancel_right,Pi.add_apply,token,Pi.single_eq_same]
    norm_num [endAt]
  · intro z _ hz
    simp [token,hz]

theorem pair (x y : V) :
    tag R (token (some x)) (token (some y)) =
      line R.base x y (partition R) + endAt R x (endAt R y (partition R)) := by
  rw [endAt_one]
  simpa only [zero_add,partition] using extract_one R 0 x y

theorem pair_twice (x y : V) :
    tag R (token (some x) + token (some x)) (token (some y) + token (some y)) =
      (2:ℝ) • line R.base x y (line R.base x y (partition R)) +
      (4:ℝ) • line R.base x y (endAt R x (endAt R y (partition R))) +
      endAt R x (endAt R x (endAt R y (endAt R y (partition R)))) := by
  rw [extract_two,add_comm (token (some x)) (token none),extract_two,pair,← endAt_one,
    ← endAt_two,map_add,map_add,map_smul,smul_add,← line_endAt]
  module

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
end

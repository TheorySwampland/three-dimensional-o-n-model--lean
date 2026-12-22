module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail.Pair

/-! Cut a marked trail at its selected visits. A position skipped
by the selection is still present in the trail. Thus visits to the
same site in other segments retain their original pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail

open Bridge.Orientation Bridge.Loop

variable {I : Type} [DecidableEq I]
local notation "B" => List (I × I)

def ways : List I → List I → ℝ
  | [], _ => 1
  | _::_, [] => 0
  | x::X, a::t => leg a x * ways X t + ways (x::X) t

@[simp] theorem ways_nil (t : List I) : ways [] t = 1 := by cases t <;> rfl

theorem ways_cons (x a : I) (X t : List I) :
    ways (x::X) (a::t) = leg a x * ways X t + ways (x::X) t := by rw [ways]

@[simp] theorem ways_empty (x : I) (X : List I) : ways (x::X) [] = 0 := by rw [ways]

theorem ways_nonneg (X t : List I) : 0 ≤ ways X t := by
  induction t generalizing X with
  | nil => cases X <;> simp
  | cons a t ih =>
    cases X with
    | nil => simp
    | cons x X => exact add_nonneg (mul_nonneg (leg_nonneg _ _) (ih _)) (ih _)

theorem ways_one (x : I) (t : List I) : ways [x] t = (t.count x : ℝ) := by
  induction t with
  | nil => simp
  | cons y t ih =>
    rw [ways_cons,ways_nil,ih,List.count_cons,Nat.cast_add]
    by_cases h : y = x <;> simp [leg,h,Ne.symm,add_comm]

private theorem ways_head {x : I} {X : List I} (h : x ∉ X) (a : I) (t : List I) :
    ways (x::X) (a::t) = leg a x * ways X (a::t) + ways (x::X) t := by
  rw [ways_cons]
  by_cases hx : x = a
  · subst a
    cases X with
    | nil => simp
    | cons y Y =>
      have hy : y ≠ x := fun hy => h (hy ▸ List.mem_cons_self)
      rw [ways_cons y]
      simp [leg,hy]
  · simp [leg,hx]

variable [Fintype I]

def through (X : List I) (a b : I) (f : B → ℝ) : B → ℝ :=
  read a b (fun t w => ways X t * f w)

@[simp] theorem through_nil (a b : I) (f : B → ℝ) : through [] a b f = link a b f := by
  simp only [through,link,ways_nil,one_mul]

theorem through_nonneg (X : List I) (a b : I) {f : B → ℝ} (hf : 0 ≤ f) :
    0 ≤ through X a b f :=
  fun _ => read_nonneg fun t w _ => mul_nonneg (ways_nonneg X t) (hf w)

private theorem through_step {x : I} {X : List I} (h : x ∉ X)
    (a b : I) (f : B → ℝ) (l : B) :
    through (x::X) a b f l = (leg a x : ℝ) * through X x b f l +
      2⁻¹ * depart a l (fun y w => through (x::X) y b f w) := by
  rw [leg_mul a x (fun z => through X z b f l)]
  unfold through
  rw [read_step a b,read_step a b]
  simp only [ways_head h,ways_empty,add_zero,add_mul,mul_assoc,read_add,read_mul,
    Bridge.Loop.depart_plus,depart_mul]
  ring

theorem through_cons {x : I} {X : List I} (h : x ∉ X) (a b : I) (f : B → ℝ) :
    through (x::X) a b f = link a x (through X x b f) := by
  funext l
  induction l using (measure (fun w : B => w.length)).wf.induction generalizing a with
  | h l ih =>
    rw [through_step h,link_step]
    exact congrArg (fun z => (leg a x : ℝ) * through X x b f l + 2⁻¹ * z)
      (depart_congr a l fun y w hw => ih w hw y)

theorem pair_ways (l : B) (a b c d : I) (X Y : List I) :
    pair l a b c d (fun t u => ways X t * ways Y u) =
      through X a c (through Y d b vac) l / slots l [a,b,c,d] := by
  have he (t : List I) :
      read d b (fun u w => ways X t * (ways Y u * vac w)) =
        fun r => ways X t * through Y d b vac r :=
    funext fun _ => read_mul _ _ _ (fun u w => ways Y u * vac w) _
  simp only [pair,mul_assoc,he]
  rfl

theorem pair_counts (l : B) (a b c d x : I) :
    pair l a b c d (fun t u => (t.count x : ℝ) * u.count x) =
      full [a,c,d,b] [x,x,x,x] l / (24 * slots l [a,b,c,d]) := by
  simp_rw [← ways_one]
  rw [pair_ways,through_cons (by simp),through_cons (by simp),through_nil,through_nil,
    link_reverse x c,link_reverse x b,four_to_one,mul_div_mul_left _ _ (by norm_num)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay.Word

/-! Pay the two edge intervals, one exceptional terminal table and
one exceptional full word. Only the first payment depends on the
intermediate table at the marked visit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Amplitude (before rest)
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
    {D H : I → Prop} {T : Test I} {Y : Finset I} {Q : (I → ℝ) → Prop}
    {m : ℝ} {J K : Cut.Joint I}

private theorem arm_le (x : I) (U : I × I) (u v : List I)
    (h : ∀ r, 0 ≤ r → r ≤ 1 → ∀ t, 0 ≤ t → t ≤ r → J r t ≤ K r t) :
    arm g x U J u v ≤ arm g x U K u v := by
  refine ENNReal.div_le_div_right (mul_le_mul_right ?_ _) _
  refine integrate_mono u zero_le_one le_rfl fun r hr h1 => ?_
  exact supported (D := fun _ => True) hr (fun _ _ => trivial) fun t ht =>
    h r hr h1 t ht.1 ht.2.1

theorem gate_price (Y : Finset I) (m : ℝ) (P : Prop)
    (hQ : MeasurableSet {t | Q t}) (x : I) (U : I × I) (u v : List I) :
    arm g x U (gate Y m P Q (Z g)) u v ≤
      arm g x U (edge Y m (Z g)) u v +
      Cut.pair g 1 x U.1 U.2 (fun t => if Q t then 1 else 0) u v +
      (if P then Cut.pair g 1 x U.1 U.2 1 u v else 0) := by
  let F := edge Y m (Z g)
  let G (_ t : I → ℝ) := if Q t then Z g t else 0
  let A (_ t : I → ℝ) := if P then Z g t else 0
  have hf : Measurable (Function.uncurry F) := measurable_edge _ _ (measurable_Z g)
  have hg : Measurable (Function.uncurry G) :=
    Measurable.ite (hQ.preimage measurable_snd) ((measurable_Z g).comp measurable_snd)
      measurable_const
  have he : arm g x U (gate Y m P Q (Z g)) u v ≤
      arm g x U (fun r t => F r t + G r t + A r t) u v :=
    arm_le g x U u v fun _ _ hr _ _ ht => gate_le Y m P Q (Z g) hr ht
  refine he.trans_eq ?_
  rw [arm_add g x U (K := fun r t => F r t + G r t) (hf.add hg) A,
    arm_add g x U hf G]
  have hg' : (Z g * fun t => if Q t then 1 else 0) = G 1 := by
    funext t
    simp [G,mul_ite]
  rw [Cut.pair,hg']
  refine congrArg₂ (· + ·) rfl ?_
  by_cases hp : P
  · simp only [A,hp,ite_true,arm,Cut.pair,mul_one]
  have hz (w : List I) (r : I → ℝ) : integrate w (fun _ => 0) r = 0 := by
    induction w generalizing r with
    | nil => rfl
    | cons i w ih => simp [integrate,primitive,ih]
  simp [arm,A,hp,hz]

theorem end_cost (hQ : MeasurableSet {t | Q t}) (x : I) (U : I × I) :
    (∑' u, ∑' v, Cut.pair g 1 x U.1 U.2 (fun t => if Q t then 1 else 0) u v) =
      ∑' w, Marked.read g 1 U.1 U.2
        (fun t => if Q t then ENNReal.ofReal (1-t x) else 0) w := by
  have h := Cut.marked g 1 x U.1 U.2 1 (F := fun t => if Q t then 1 else 0)
    (Measurable.ite hQ measurable_const measurable_const)
  simpa only [Pi.one_apply,one_mul,ite_mul,zero_mul] using h.symm

theorem route_cost (A : List I → Prop) (x : I) (U : I × I) :
    (∑' u, ∑' v, if A (u.reverse++v.tail) then Cut.pair g 1 x U.1 U.2 1 u v else 0) =
      ∑' w, if A w then Marked.read g 1 U.1 U.2 (fun t => ENNReal.ofReal (1-t x)) w
        else 0 := by
  have h := Cut.marked_one g 1 x U.1 U.2 (fun w => if A w then 1 else 0)
  simpa only [Pi.one_apply,ite_mul,one_mul,zero_mul] using h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay

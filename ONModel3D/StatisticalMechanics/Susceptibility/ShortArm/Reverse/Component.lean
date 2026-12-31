module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reverse.Balance
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reverse.Zero
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Path.Basic
import Mathlib.Tactic

/-! Reverse the open component of the first site. Until the component
hits the wall it sees none of the auxiliary profiles, so its contribution
to a pair with a wall site vanishes exactly. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reverse

open ExternalField (Profile)
open ExternalField.Decay (Internal tail head)
open FixedCenter.Large.Sign (flip flip_hidden unit unit_one)
open ShortArm.Flag (Bond axis bonds conn conn_edge conn_trans conn_symm conn_refl hit)
open PhaseDiagram.Decay.Radial (rad mem_box_iff)
open LeeYang (mean projection)

variable {N : ℕ+} {a : Fin N} {r : ℕ} {w : Profile N} {A : Finset Bond}
    {K : Type} [Fintype K] {J : K → ↥(box r) → ℝ} {x y : ↥(box r)}

open Classical in
private noncomputable def signs (A : Finset Bond) (x i : ↥(box r)) : ℤˣ :=
  if conn A x.val i.val then -1 else 1

private theorem edge (A : Finset Bond) (x : ↥(box r)) (e : Internal (box r))
    (he : e.val ∈ A) : signs A x (tail e) = signs A x (head e) := by
  classical
  have h : conn A (tail e).val (head e).val := conn_edge he
  have hi : conn A x.val (tail e).val ↔ conn A x.val (head e).val :=
    ⟨fun hx => conn_trans hx h,fun hx => conn_trans hx (conn_symm h)⟩
  simp only [signs,hi]

private theorem extra (a : Fin N) (hs : ∀ k i, rad i.val < r → J k i = 0)
    (hn : ¬hit A x.val (Wire.wall r)) (σ : Pattern N (box r)) :
    Wire.extra a J (flip a (signs A x) σ) = Wire.extra a J σ := by
  classical
  refine Finset.sum_congr rfl fun k _ => congrArg Real.log (congrArg Real.cosh ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : conn A x.val i.val
  · have h : rad i.val < r := (mem_box_iff.mp i.property).lt_of_ne fun he =>
      hn ⟨i.val,Finset.mem_filter.mpr ⟨i.property,he⟩,hi⟩
    rw [hs k i h,zero_mul,zero_mul]
  rw [flip_hidden,signs,ite_eq_right hi,unit_one,one_mul]

theorem uncovered (β : ℝ) (he : ∀ z, w z a = 0)
    (hs : ∀ k i, rad i.val < r → J k i = 0) (hy : y ∈ Wire.face r)
    (hn : ¬hit A x.val (Wire.wall r)) :
    mean (Wire.action β a (box r) w J) (fun σ =>
      Flag.weight β (bonds (box r)) (axis a σ) A * ((σ x).val a * (σ y).val a)) = 0 := by
  classical
  have hxy : ¬conn A x.val y.val := fun h =>
    hn ⟨y.val,Finset.mem_filter.mpr ⟨y.property,(Finset.mem_filter.mp hy).2⟩,h⟩
  have hx : unit (signs A x x) = -1 := by simp [signs,conn_refl,unit]
  have hy' : unit (signs A x y) = 1 := by simp [signs,hxy]
  refine cancel a (signs A x) fun σ => ?_
  have hw := balance β he A (signs A x) σ (edge A x) (extra a hs hn σ)
  rw [flip_hidden,flip_hidden,hx,hy',neg_one_mul,one_mul,neg_mul,mul_neg,neg_mul,
    mul_right_comm,hw,mul_right_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reverse

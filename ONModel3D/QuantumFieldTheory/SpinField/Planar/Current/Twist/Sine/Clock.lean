module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Window

/-! On the periodic graph, two transverse charge-two labels either
mark one field-to-field line twice or cut a rooted loop once. Keeping
both orders in the first alternative determines the normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine

open StatisticalMechanics Susceptibility.Average PhaseDiagram NonGaussian
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (tilt mean_shift)
open Current.Field Trail

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

def clock (V : Type) [Fintype V] : Weight V := duration Finset.univ id

def rooted (x : V) : ℝ :=
  line R.base x x (clock V * Trail.partition R) full / R.Z 1

theorem mark_loop (x y : V) :
    direct R x y = 2 * line R.base x x (time y * Trail.partition R) full / R.Z 1 := by
  have hm := mark_route R.base (Pi.single x 1) x y (Trail.partition R)
  change radius y * line R.base x x (Trail.partition R) -
      line R.base x x (radius y * Trail.partition R) =
    line R.base x y (line R.base y x (Trail.partition R)) at hm
  rw [line_symm R.base y x] at hm
  rw [direct,← hm,time,sub_mul,one_mul,map_sub,ContinuousMap.sub_apply,ContinuousMap.sub_apply,
    ContinuousMap.mul_apply,show radius y full = 1 from rfl,one_mul]

theorem direct_sum (x : V) : ∑ y, direct R x y = 2 * rooted R x := by
  simp only [mark_loop,rooted,clock,duration,Finset.sum_mul,id_eq,map_sum,
    ContinuousMap.sum_apply,← Finset.sum_div,← Finset.mul_sum,mul_div_assoc]

variable {L : Side} {h : ℝ}

theorem disjoint_shift (hh : 0 ≤ h) (x y : Cube L) :
    disjoint (rotor L hh) x y = disjoint (rotor L hh) (x-y) 0 := by
  let F (σ : Cube L → Spin 2) :=
    XY.re (XY.points (Cube L) σ (x-y) ^ 2 * XY.points (Cube L) σ 0 ^ 2)
  have hd (i : Cube L) : Continuous fun σ : Cube L → Spin 2 => XY.points (Cube L) σ i :=
    XY.point.continuous.comp (continuous_apply i)
  have hf : Continuous F := XY.continuous_re.comp (((hd _).pow 2).mul ((hd 0).pow 2))
  have ht := mean_shift betaChi (project L) 0 h hf y
  rw [disjoint_eq,disjoint_eq,Rotor.read_spin,Rotor.read_spin,rotor_spin]
  change LeeYang.mean (tilt betaChi (project L) 0 h)
    (fun σ => XY.re (XY.point (σ x) ^ 2 * XY.point (σ y) ^ 2)) = _
  refine Eq.trans ?_ ht
  refine congrArg _ (funext fun σ => ?_)
  change _ = XY.re (XY.point (σ (y+(x-y))) ^ 2 * XY.point (σ (y+0)) ^ 2)
  rw [add_sub_cancel,add_zero]

theorem pair_split (hh : 0 ≤ h) (x y : Cube L) :
    2 * periodicSine L h (x-y) =
      direct (rotor L hh) x y + expectation (rotor L hh) (time x * time y) := by
  have hs := neutral_split (rotor L hh) x y
  rw [periodic_neutral,periodic_split,disjoint_shift hh x y] at hs
  linarith only [hs]

theorem row_split (hh : 0 ≤ h) (x : Cube L) :
    2 * ∑ z, periodicSine L h z = 2 * rooted (rotor L hh) x +
      expectation (rotor L hh) (time x * clock (Cube L)) := by
  rw [← Equiv.sum_comp (Equiv.subLeft x) (periodicSine L h),Finset.mul_sum]
  change (∑ y, 2 * periodicSine L h (x-y)) = _
  simp only [pair_split hh,Finset.sum_add_distrib,direct_sum,clock,duration,id_eq,
    Finset.mul_sum,map_sum]

/-- Exact periodic decomposition. No moment hypothesis on either
kind of path is used. -/
theorem row_identity (hh : 0 ≤ h) (L : Side) :
    Fintype.card (Cube L) * (2 * ∑ z, periodicSine L h z) =
      2 * (∑ x, rooted (rotor L hh) x) +
        expectation (rotor L hh) (clock (Cube L) ^ 2) := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => row_split hh (L := L) x)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,← map_sum,← Finset.sum_mul] at he
  rw [sq]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine
end

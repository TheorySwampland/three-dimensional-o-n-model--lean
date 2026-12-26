module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Patch.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Total

/-! The active units dominate the unboosted endpoint comparisons.
All external labels stay outside the active set, so their prescribed
product survives the patch exactly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open Free (Dose Legs)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {A T η : ℝ} {B m : K → ℝ} {a b : Site → ℝ} {P N : Legs}

namespace Access

variable (he : Access ν f A B a b P N) (m : K → ℝ)
include he

theorem upper_eq {i : Bool × Site} (hi : i ∈ P) : upper f A m a i.2 = a i.2 :=
  patch_outside _ _ fun k => (he.left i hi k).1

theorem lower_eq {i : Bool × Site} (hi : i ∈ N) : lower f B m b i.2 = b i.2 :=
  patch_outside _ _ fun k => (he.right i hi k).1

theorem load :
    Probe.load (upper f A m a) (lower f B m b) P N = Probe.load a b P N := by
  unfold Probe.load
  exact congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left fun _ hi => he.upper_eq m hi))
    (congrArg List.prod (List.map_congr_left fun _ hi => he.lower_eq m hi))

end Access

theorem Ordered.visible (h : Ordered ν f A B m T η) (he : Access ν f A B a b P N) :
    Visible ν (Layer.total f Finset.univ) (upper f A m a) (lower f B m b) P N where
  left i hi := by
    constructor
    · rw [total_apply]
      exact Finset.sum_eq_zero fun k _ => (he.left i hi k).1
    intro x hx
    obtain ⟨k,_,hk⟩ := (total_ne h.pos Finset.univ x).mp hx
    rw [he.upper_eq m hi]
    exact ((he.left i hi k).2 x hk).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.le_lower b hk) (he.ha _).le) (by norm_num))
  right i hi := by
    constructor
    · rw [total_apply]
      exact Finset.sum_eq_zero fun k _ => (he.right i hi k).1
    intro x hx
    obtain ⟨k,_,hk⟩ := (total_ne h.pos Finset.univ x).mp hx
    rw [he.lower_eq m hi]
    exact ((he.right i hi k).2 x hk).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.le_upper a hk) (he.hb _).le) (by norm_num))
  plain i hi j hj hij := by
    rw [he.upper_eq m hi,he.lower_eq m hj]
    exact he.plain i hi j hj hij

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

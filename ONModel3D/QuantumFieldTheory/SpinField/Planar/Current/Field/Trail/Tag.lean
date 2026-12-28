module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Time
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Endpoint

/-! Extraction of a single physical strand. A charge can terminate at
one of the opposite physical labels or hit the field. In the second
case the physical path ends immediately and the field vertex receives
the charge for the remaining moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open NonGaussian.Bridge StatisticalMechanics.Susceptibility.Average
open Sector
open Rotor (extend extend_nonneg extend_update extend_some continuous_extend)

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

def half (x : V) := R.f x / 2

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem half_nonneg (x : V) : 0 ≤ half R x := div_nonneg (R.field x) zero_le_two

def token (x : Option V) : Option V → ℕ := Pi.single x 1

def tag (p n : Option V → ℕ) : Weight V := cut
  ⟨fun q => tagged R.graph (extend q) p n,
    (continuous_tagged R.graph p n).comp continuous_extend⟩

omit [DecidableEq V] in
theorem tag_apply (p n : Option V → ℕ) (q : Radius V) :
    tag R p n q = tagged R.graph (extend q.val) p n := rfl

omit [DecidableEq V] in
theorem tag_nonneg (p n : Option V → ℕ) : 0 ≤ tag R p n :=
  fun _ => tagged_nonneg _ _ _ _

omit [DecidableEq V] in
theorem tag_comm (p n : Option V → ℕ) : tag R p n = tag R n p := by
  ext q
  rw [tag_apply,tag_apply,tagged_eq,tagged_eq,residual_comm]

theorem extract (p n : Option V → ℕ) (x : V) :
    tag R (p + token (some x)) n =
      (∑ y, (n (some y):ℝ) • line R.base x y (tag R p (n - token (some y)))) +
      route R.base (half R) x (tag R (p + token none) n) := by
  let F : Column V := (∑ y, (n (some y):ℝ) • stop y (tag R p (n - token (some y)))) +
    start (half R) (tag R (p + token none) n)
  let G : Column V := fun y => tag R (p + token (some y)) n
  have hF (y : V) : F y = (n (some y):ℝ) • hold y (tag R p (n - token (some y))) +
      half R y • hold y (tag R (p + token none) n) := by
    simp [F,Finset.sum_apply,stop_apply,start_apply,smul_ite]
  have he : paths R.base F = G := by
    rw [paths_eq]
    funext y
    rw [Pi.add_apply,hF,step_apply]
    unfold G tag
    simp only [hold_cut]
    ext q
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.sum_apply,
      smul_eq_mul,cut_apply,Transfer.hold_apply,ContinuousMap.coe_mk]
    have ht := tagged_step R.graph _ (extend_nonneg q.property.1) p n (some y)
    rw [R.jump_split,← add_assoc] at ht
    simp only [← extend_update,extend_some] at ht
    exact ht
  change G x = _
  rw [← he]
  simp only [F,map_add,map_sum,map_smul,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
    line_apply,route_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
end

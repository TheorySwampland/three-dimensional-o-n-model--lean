module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Line

/-! Reversing a physical field path and marking an arbitrary visit.
All identities hold for signed terminal readings. No bound on the
length of the path or the number of repeated visits is imposed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open Filter NonGaussian StatisticalMechanics.Susceptibility.Average
open scoped Topology

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (g : Bridge.Graph V E)

theorem reverse (f : V → ℝ) (x : V) (F : Weight V) :
    route g f x F = ∑ y, f y • line g y x F := by
  let G := lift F
  have h₁ : start f F = fun y => cut (Transfer.load f G y) := by
    funext y
    rw [start_apply,Transfer.load,map_smul,← hold_cut,show cut G = F from cut_lift F]
  have h₂ : stop x F = fun y => cut (Transfer.put x (Transfer.hold x G) y) := by
    funext y
    rw [stop_apply,Transfer.put_apply]
    split
    · subst y
      rw [← hold_cut,show cut G = F from cut_lift F]
    · rw [map_zero]
  simp only [route_apply,line_apply,h₁,h₂]
  refine tendsto_nhds_unique (paths_cut g (Transfer.load f G) x)
    ((tendsto_finsetSum Finset.univ fun y _ =>
      (paths_cut g (Transfer.put x (Transfer.hold x G)) y).const_smul (f y)).congr ?_)
  intro n
  rw [← Transfer.reverse]
  simp only [Transfer.out,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul]

theorem line_symm (x y : V) (F : Weight V) : line g x y F = line g y x F := by
  rw [line,reverse]
  simp [Pi.single_apply,ite_smul]

theorem route_slide (f : V → ℝ) (L : Weight V →ₗ[ℝ] Weight V)
    (hL : ∀ y G, L (hold y G) = hold y (L G)) (x : V) (F : Weight V) :
    route g f x (L F) = L (route g f x F) := by
  refine congrFun ((paths_eq g (start f (L F)) (fun y => L (route g f y F))).mpr ?_) x
  funext y
  rw [Pi.add_apply,start_apply,step_apply,route_eq]
  simp only [map_add,map_smul,map_sum,hL]

theorem route_hold (f : V → ℝ) (x y : V) (F : Weight V) :
    route g f x (hold y F) = hold y (route g f x F) :=
  route_slide g f (hold y) (hold_comm y) x F

theorem route_comm (f w : V → ℝ) (x y : V) (F : Weight V) :
    route g f x (route g w y F) = route g w y (route g f x F) :=
  route_slide g f (route g w y) (route_hold g w y) x F

theorem line_route (f : V → ℝ) (x y z : V) (F : Weight V) :
    line g x y (route g f z F) = route g f z (line g x y F) :=
  route_comm g (Pi.single y 1) f x z F

theorem line_comm (x y u v : V) (F : Weight V) :
    line g x y (line g u v F) = line g u v (line g x y F) :=
  route_comm g (Pi.single y 1) (Pi.single v 1) x u F

private theorem rate (f : V → ℝ) (x : V) (F : Weight V) :
    route g f x F = hold x (f x • F + ∑ y, g.jump x y • route g f y F) := by
  rw [route_eq]
  simp only [map_add,map_sum,map_smul]

/-- The commutator with multiplication by the squared radius is a
single mark. The two parts use the same residual configuration. -/
theorem mark_route (f : V → ℝ) (a x : V) (F : Weight V) :
    radius x * route g f a F - route g f a (radius x * F) =
      line g a x (route g f x F) := by
  let H (y : V) := radius x * route g f y F - route g f y (radius x * F)
  refine (congrFun ((paths_eq g (stop x (route g f x F)) H).mpr ?_) a).symm
  funext y
  rw [Pi.add_apply,stop_apply,step_apply]
  let K := f y • F + ∑ i, g.jump y i • route g f i F
  have he : radius x * route g f y F - hold y (radius x * K) =
      if y = x then hold y (route g f x F) else 0 := by
    rw [rate g f y F,mark_hold]
    by_cases h : y = x
    · subst y
      rw [ite_eq_left rfl,ite_eq_left rfl]
      exact congrArg (hold x) (rate g f x F).symm
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  rw [← he]
  unfold H K
  rw [route_eq g f y (radius x * F)]
  simp only [mul_add,mul_smul_comm,Finset.mul_sum,map_add,map_sum,map_smul,map_sub,
    smul_sub,Finset.sum_sub_distrib]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

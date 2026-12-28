module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Record

/-! Insert an additional mark at each possible position in an ordered
chain. The endpoints are physical visits even when the path starts or
terminates on a site already marked earlier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open NonGaussian StatisticalMechanics.Susceptibility.Average

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

theorem time_route (g : Bridge.Graph V E) (f : V → ℝ) (a x : V) (F : Weight V) :
    route g f a (time x * F) =
      time x * route g f a F + line g a x (route g f x F) := by
  rw [time,sub_mul,one_mul,map_sub,sub_mul,one_mul,← mark_route]
  abel

theorem time_line (a b x : V) (F : Weight V) :
    line R.base a b (time x * F) =
      time x * line R.base a b F + line R.base a x (line R.base x b F) :=
  time_route R.base (Pi.single b 1) a x F

theorem time_endAt (a x : V) (F : Weight V) :
    endAt R a (time x * F) =
      time x * endAt R a F + line R.base a x (endAt R x F) :=
  time_route R.base (half R) a x F

def two (a b : V) (F : Weight V) :=
  line R.base a b (endAt R a (endAt R b F))

def three (a b c : V) (F : Weight V) :=
  line R.base a b (line R.base b c (endAt R a (endAt R c F)))

def four (a b c d : V) (F : Weight V) :=
  line R.base a b (line R.base b c (line R.base c d (endAt R a (endAt R d F))))

theorem insert_two (a b x : V) (F : Weight V) :
    two R a b (time x * F) =
      time x * two R a b F + three R x a b F + three R a x b F + three R a b x F := by
  unfold two three
  rw [time_endAt R b,map_add,time_endAt R a,← line_endAt,map_add,map_add,time_line,
    line_symm R.base a x (endAt R x _),line_comm R.base a b x a]
  abel

theorem insert_three (a b c x : V) (F : Weight V) :
    three R a b c (time x * F) = time x * three R a b c F +
      four R x a b c F + four R a x b c F + four R a b x c F + four R a b c x F := by
  unfold three four
  rw [time_endAt R c,map_add,time_endAt R a,← line_endAt,map_add,map_add,map_add,time_line R b c,
    map_add,map_add,time_line R a b,line_symm R.base a x (endAt R x _),
    line_comm R.base b c x a,line_comm R.base a b x a]
  abel

theorem two_full_time (a b x : V) (F : Weight V) :
    two R a b (time x * F) full =
      three R x a b F full + three R a x b F full + three R a b x F full := by
  rw [insert_two]
  simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,show time x full = 0 from sub_self _,
    zero_mul,zero_add]

theorem three_full_time (a b c x : V) (F : Weight V) :
    three R a b c (time x * F) full =
      four R x a b c F full + four R a x b c F full + four R a b x c F full +
        four R a b c x F full := by
  rw [insert_three]
  simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,show time x full = 0 from sub_self _,
    zero_mul,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
end

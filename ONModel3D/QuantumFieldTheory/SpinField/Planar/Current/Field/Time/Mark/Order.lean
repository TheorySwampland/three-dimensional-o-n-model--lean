module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Insert

/-! Time moments as sums over ordered cuts, with full label multiplicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open NonGaussian.Bridge StatisticalMechanics.Susceptibility.Average Trail

open Component (toField toField_nil toField_cons)

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

omit [DecidableEq V] [Fintype V] in
private theorem sum_apply (q : Radius V) (L : List (List V)) (P : List V → Weight V) :
    (L.map P).sum q = (L.map fun k => P k q).sum := by
  induction L with
  | nil => rfl
  | cons k L ih => rw [List.map_cons,List.sum_cons,ContinuousMap.add_apply,ih,
      List.map_cons,List.sum_cons]

omit [DecidableEq V] [Fintype V] in
private theorem expand (P : List V → Module.End ℝ (Weight V)) (q : Radius V)
    (hi : ∀ (x : V) (l : List V) (F : Weight V),
      P l (elapsed q x * F) = elapsed q x * P l F +
        ((List.permutations'Aux x l).map fun k => P k F).sum)
    (l : List V) (F : Weight V) :
    P [] ((l.map (elapsed q)).prod * F) q =
      (l.permutations'.map fun k => P k F q).sum := by
  induction l generalizing F with
  | nil => simp [List.permutations']
  | cons x l ih =>
    rw [List.map_cons,List.prod_cons,mul_comm (elapsed q x),mul_assoc,ih,
      List.permutations']
    generalize l.permutations' = L
    induction L with
    | nil => rfl
    | cons k L hk =>
      rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,
        hk,hi,ContinuousMap.add_apply,ContinuousMap.mul_apply,elapsed_apply,sub_self,
        zero_mul,zero_add,sum_apply]

omit [DecidableEq V] [Fintype V] in
private theorem normalized (c z : ℝ) (L : List (List V)) (P : List V → ℝ) :
    c * (L.map P).sum / z = (L.map fun k => c * P k / z).sum := by
  induction L with
  | nil => simp
  | cons k L h => rw [List.map_cons,List.sum_cons,mul_add,add_div,h,List.map_cons,List.sum_cons]

/-- Site-to-field time moments, for arbitrary terminal data and initial radii. -/
theorem site_order (q : Radius V) (y : V) (l : List V) (F : Weight V) :
    endAt R y ((l.map (elapsed q)).prod * F) q =
      (l.permutations'.map fun k => toField R y k F q).sum :=
  expand (toField R y) q (fun x => insert_site R q x y) l F

/-- Field-to-field time moments, retaining both orientations. -/
theorem field_order (q : Radius V) (l : List V) (F : Weight V) :
    field R.base (half R) ((l.map (elapsed q)).prod * F) q =
      (l.permutations'.map fun k => fromField R k F q).sum :=
  expand (fromField R) q (insert_field R q) l F

theorem fromRadius_prod (q : Radius V) (y : V) (l : List V) :
    fromRadius R q y (l.map (elapsed q)).prod =
      (l.permutations'.map fun k => toField R y k (partition R) q / R.Z q.val).sum := by
  rw [fromRadius_apply,site_order]
  simpa only [one_mul] using
    normalized 1 (R.Z q.val) l.permutations' (fun k => toField R y k (partition R) q)

theorem fromSite_prod (y : V) (l : List V) :
    fromSite R y (l.map time).prod =
      (l.permutations'.map fun k => toField R y k (partition R) full / R.Z 1).sum := by
  have he : elapsed (full : Radius V) = time := funext elapsed_full
  rw [← he]
  exact fromRadius_prod R full y l

theorem expectation_prod (l : List V) :
    expectation R (l.map time).prod =
      (l.permutations'.map fun k => 2 * fromField R k (partition R) full / R.Z 1).sum := by
  have he : elapsed (full : Radius V) = time := funext elapsed_full
  rw [expectation_apply,← he,field_order,normalized]

theorem fromRadius_first (q : Radius V) (y x : V) :
    fromRadius R q y (elapsed q x) =
      line R.base y x (endAt R x (partition R)) q / R.Z q.val := by
  rw [fromRadius_apply,elapsed_endAt,ContinuousMap.add_apply,ContinuousMap.mul_apply,
    elapsed_apply,sub_self,zero_mul,zero_add]

theorem fromSite_first (y x : V) :
    fromSite R y (time x) =
      line R.base y x (endAt R x (partition R)) full / R.Z 1 := by
  rw [← elapsed_full]
  exact fromRadius_first R full y x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Definition

/-! Read signed seam coordinates on an ordinary flat square and move
one lattice edge while staying inside the chosen tile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

def Valid (m : ℕ+) (x : ℤ) : Prop :=
  0 ≤ x ∧ x < m.val

theorem depth_valid (m : ℕ+) (i : Fin 2) {d : ℤ} (hd : Valid m d) :
    Valid m (depth m i d) := by
  unfold Valid at *
  unfold depth
  split_ifs <;> omega

theorem position_tile (m : ℕ+) (i j k : Fin 2) (d v : ℤ) :
    (position m i j k d v).tile = piece i j k := rfl

theorem position_normal (m : ℕ+) (i j k : Fin 2) (v : ℤ) {d : ℤ} (hd : Valid m d) :
    (position m i j k d v).coord (normal i j k) = depth m i d := by
  simp only [position, Cell.wrap, shape, ite_true]
  have h := depth_valid m i hd
  exact Int.emod_eq_of_lt h.1 h.2

theorem position_tangent (m : ℕ+) (i j k : Fin 2) (d : ℤ) {v : ℤ} (hv : Valid m v) :
    (position m i j k d v).coord (other (normal i j k)) = v := by
  simp only [position, Cell.wrap, shape, ite_eq_right (other_ne _)]
  exact Int.emod_eq_of_lt hv.1 hv.2

theorem position_inj (m : ℕ+) (i j : Fin 2) {k k' : Fin 2} {d d' v v' : ℤ}
    (hd : Valid m d) (hv : Valid m v) (hd' : Valid m d') (hv' : Valid m v')
    (hsep : d < v') (_hsep' : d' < v)
    (he : position m i j k d v = position m i j k' d' v') :
    k = k' ∧ d = d' ∧ v = v' := by
  have hk : k = k' := by
    by_cases hi : i = 0
    · have h := congrArg (fun p : Square m => p.tile) he
      simpa only [position_tile, piece, ite_eq_left hi] using h
    rcases either_axis k' k with h|h
    · exact h
    have h₁ : (position m i j k d v).coord k = d := by
      simpa only [normal, depth, ite_eq_right hi] using position_normal m i j k v hd
    have h₂ : (position m i j k' d' v').coord (other k') = v' := by
      simpa only [normal, ite_eq_right hi] using position_tangent m i j k' d' hv'
    have he' := congrArg (fun p : Square m => p.coord k) he
    rw [h₁, h, h₂] at he'
    exact (ne_of_lt hsep he').elim
  subst k'
  have hn := congrArg (fun p : Square m => p.coord (normal i j k)) he
  have ht := congrArg (fun p : Square m => p.coord (other (normal i j k))) he
  rw [position_normal m i j k v hd, position_normal m i j k v' hd'] at hn
  rw [position_tangent m i j k d hv, position_tangent m i j k d' hv'] at ht
  refine ⟨rfl, ?_, ht⟩
  unfold depth at hn
  split_ifs at hn <;> omega

theorem position_inside (m : ℕ+) (i j k q : Fin 2) {d v d' v' : ℤ}
    (hd : Valid m d) (hv : Valid m v) (hd' : Valid m d') (hv' : Valid m v')
    (hn : depth m i d' = depth m i d + if normal i j k = q then 1 else 0)
    (ht : v' = v + if other (normal i j k) = q then 1 else 0) :
    (Gluing.flat (shape m)).step q (position m i j k d v) = position m i j k d' v' := by
  let x := position m i j k d v
  let y := position m i j k d' v'
  have hcoord (r : Fin 2) : y.coord r = x.coord r + if r = q then 1 else 0 := by
    rcases either_axis (normal i j k) r with hr|hr
    · rw [hr]
      exact (position_normal m i j k v' hd').trans
        (hn.trans (congrArg (· + _) (position_normal m i j k v hd).symm))
    rw [hr]
    exact (position_tangent m i j k d' hv').trans
      (ht.trans (congrArg (· + _) (position_tangent m i j k d hv).symm))
  have hin : x.coord q + 1 < (shape m x.tile q).val := by
    change x.coord q + 1 < m.val
    have h := (y.valid q).2
    change y.coord q < m.val at h
    simpa only [hcoord q, ite_true] using h
  obtain ⟨htile, hupdate⟩ := (Gluing.flat (shape m)).step_inner hin
  refine Cell.ext htile fun r => ?_
  rw [hupdate, hcoord]
  by_cases hr : r = q
  · subst r
    rw [Function.update_self, ite_eq_left rfl]
  rw [Function.update_of_ne hr, ite_eq_right hr, add_zero]

theorem step_tangent (m : ℕ+) (i j k : Fin 2) {d v : ℤ}
    (hd : Valid m d) (hv : Valid m v) (hv' : Valid m (v+1)) :
    (Gluing.flat (shape m)).step (other (normal i j k)) (position m i j k d v) =
      position m i j k d (v+1) := by
  apply position_inside m i j k _ hd hv hd hv'
  · rw [ite_eq_right (Ne.symm (other_ne _)), add_zero]
  rw [ite_eq_left rfl]

theorem step_normal_far (m : ℕ+) (j k : Fin 2) {d v : ℤ}
    (hd : Valid m d) (hd' : Valid m (d+1)) (hv : Valid m v) :
    (Gluing.flat (shape m)).step (normal 0 j k) (position m 0 j k (d+1) v) =
      position m 0 j k d v := by
  apply position_inside m 0 j k _ hd' hv hd hv
  · simp only [depth, ite_true]
    omega
  rw [ite_eq_right (other_ne _), add_zero]

theorem step_normal_near (m : ℕ+) (i j k : Fin 2) {d v : ℤ} (hi : i ≠ 0)
    (hd : Valid m d) (hd' : Valid m (d+1)) (hv : Valid m v) :
    (Gluing.flat (shape m)).step (normal i j k) (position m i j k d v) =
      position m i j k (d+1) v := by
  apply position_inside m i j k _ hd hv hd' hv
  · simp only [depth, ite_true, ite_eq_right hi]
  rw [ite_eq_right (other_ne _), add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end

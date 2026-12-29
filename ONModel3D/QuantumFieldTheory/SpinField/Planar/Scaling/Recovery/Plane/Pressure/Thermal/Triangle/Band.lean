module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Position

/-! Integer coordinates in a band crossing one triangular seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

def side (u : ℤ) : Fin 2 := if u ≤ 0 then 0 else 1

def distance (u : ℤ) : ℤ := if u ≤ 0 then -u else u-1

def cell (m : ℕ+) (i j : Fin 2) (x u v : ℤ) : Square m :=
  position m i j (side u) (distance u) (x+v)

theorem distance_valid (m : ℕ+) {n : ℕ} {x u : ℤ}
    (h₀ : (2*n : ℤ) ≤ x) (h₁ : x+2*n < m.val) (hu : Within n u) :
    Valid m (distance u) := by
  unfold Within at hu
  unfold Valid distance
  split_ifs <;> omega

theorem tangent_valid (m : ℕ+) {n : ℕ} {x v : ℤ}
    (h₀ : (2*n : ℤ) ≤ x) (h₁ : x+2*n < m.val) (hv : Within n v) :
    Valid m (x+v) := by
  unfold Within at hv
  unfold Valid
  omega

private theorem side_eq_of_position (m : ℕ+) (i j : Fin 2)
    {k k' : Fin 2} {d d' v v' : ℤ} (hd : Valid m d) (hv' : Valid m v')
    (hsep : d < v') (he : position m i j k d v = position m i j k' d' v') :
    k = k' := by
  by_cases hi : i = 0
  · have h := congrArg (fun p : Square m => p.tile) he
    simpa only [position_tile, piece, ite_eq_left hi] using h
  rcases either_axis k' k with hk|hk
  · exact hk
  have hleft : (position m i j k d v).coord k = d := by
    simpa only [normal, depth, ite_eq_right hi] using position_normal m i j k v hd
  have hright : (position m i j k' d' v').coord (other k') = v' := by
    simpa only [normal, ite_eq_right hi] using position_tangent m i j k' d' hv'
  have h := congrArg (fun p : Square m => p.coord k) he
  rw [hleft, hk, hright] at h
  exact (ne_of_lt hsep h).elim

theorem cell_injective (m : ℕ+) (i j : Fin 2) (x : ℤ) {n : ℕ} {u u' v v' : ℤ}
    (h₀ : (2*n : ℤ) ≤ x) (h₁ : x+2*n < m.val)
    (hu : Within n u) (hu' : Within n u') (hv : Within n v) (hv' : Within n v')
    (he : cell m i j x u v = cell m i j x u' v') :
    u = u' ∧ v = v' := by
  have hd := distance_valid m h₀ h₁ hu
  have hd' := distance_valid m h₀ h₁ hu'
  have ht := tangent_valid m h₀ h₁ hv
  have ht' := tangent_valid m h₀ h₁ hv'
  have sep {w z : ℤ} (hw : Within n w) (hz : Within n z) (hp : 0 < w) :
      distance w < x+z := by
    unfold Within at hw hz
    rw [distance, ite_eq_right (not_le.mpr hp)]
    omega
  change position m i j (side u) (distance u) (x+v) =
    position m i j (side u') (distance u') (x+v') at he
  have hs : side u = side u' := by
    by_cases h : 0 < u
    · exact side_eq_of_position m i j hd ht' (sep hu hv' h) he
    by_cases h' : 0 < u'
    · exact (side_eq_of_position m i j hd' ht (sep hu' hv h') he.symm).symm
    simp only [side, ite_eq_left (le_of_not_gt h), ite_eq_left (le_of_not_gt h')]
  rw [← hs] at he
  have hn := congrArg (fun p : Square m => p.coord (normal i j (side u))) he
  have htv := congrArg (fun p : Square m => p.coord (other (normal i j (side u)))) he
  rw [position_normal m i j (side u) (x+v) hd,
    position_normal m i j (side u) (x+v') hd'] at hn
  rw [position_tangent m i j (side u) (distance u) ht,
    position_tangent m i j (side u) (distance u') ht'] at htv
  have hdist : distance u = distance u' := by
    unfold depth at hn
    split_ifs at hn <;> omega
  refine ⟨?_, add_left_cancel htv⟩
  unfold side at hs
  unfold distance at hdist
  by_cases h : u ≤ 0 <;> by_cases h' : u' ≤ 0 <;> simp [h, h'] at hs hdist <;> omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end

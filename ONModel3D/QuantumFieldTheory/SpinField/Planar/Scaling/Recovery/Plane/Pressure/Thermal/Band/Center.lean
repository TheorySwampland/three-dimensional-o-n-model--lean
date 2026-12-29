module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Cover

/-! Embed each temporal cover piece into one local band of the glued surface. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

namespace Band

variable {I : Type} {D : Shape I} {i : I}

private def center {W H : ℕ} (p : Piece W H) (k : Fin 2) : ℕ :=
  if k = 0 then p.x else p.y

private theorem center_lt (p : Piece (D i 0).val (D i 1).val) (k : Fin 2) :
    center p k < (D i k).val := by
  have h₁ : other 0 = 1 := by decide
  rcases either_axis 0 k with rfl | hk
  · simpa [center] using p.xW
  · subst k
    simpa [center,h₁] using p.yH

private theorem center_diff (p : Piece (D i 0).val (D i 1).val)
    {c : Cell D} (h : p.Covers ((c.coord 0).toNat,(c.coord 1).toNat)) (k : Fin 2) :
    Within p.r (c.coord k - center p k) := by
  have h₀ := Int.toNat_of_nonneg (c.valid 0).1
  have h₁ := Int.toNat_of_nonneg (c.valid 1).1
  have hother : other 0 = 1 := by decide
  unfold Piece.Covers at h
  rcases h with ⟨hx,hx',hy,hy'⟩
  rcases either_axis 0 k with rfl | hk
  · simp only [center,ite_true,Within]
    omega
  · subst k
    simp [hother,center,Within]
    omega

private theorem within_four {r : ℕ} {u : ℤ} (h : Within r u) : Within (4*r) u := by
  unfold Within at *
  omega

theorem of_temporal_piece (s : Gluing D) (i : I) (p : Piece (D i 0).val (D i 1).val)
    (hp : p.Temporal) (hr : 0 < p.r) (hs : ∀ i j, 16*p.r ≤ (D i j).val) :
    ∃ (j : Fin 2) (b : Band s j (4*p.r)),
      ∀ c : Cell D, c.tile = i → p.Covers ((c.coord 0).toNat,(c.coord 1).toNat) →
        ∃ u v, Within p.r u ∧ Within p.r v ∧ b.cell u v = c := by
  have h₀ : other 1 = 0 := by decide
  have h₁ : other 0 = 1 := by decide
  obtain ⟨j,hk,hk'⟩ :
      ∃ j : Fin 2, 8*p.r ≤ center p (other j) ∧ center p (other j) + 8*p.r < (D i (other j)).val := by
    rcases hp hr with h | h
    · exact ⟨1,by simpa [h₀,center] using h⟩
    exact ⟨0,by simpa [h₁,center] using h⟩
  have hj := center_lt p j
  have hi := hs i j
  by_cases hhalf : 4*p.r ≤ center p j
  · have hn := hs (s.across j i) j
    let b : Band s j (4*p.r) :=
      { i := i
        x := (center p j : ℤ) + 1 - (D i j).val
        y := center p (other j)
        lower := by omega
        upper := by omega
        span := by omega
        bottom := by omega
        top := by omega }
    refine ⟨j,b,?_⟩
    intro c hci hc
    let u : ℤ := c.coord j - center p j
    let v : ℤ := c.coord (other j) - center p (other j)
    have hu : Within p.r u := center_diff p hc j
    have hv : Within p.r v := center_diff p hc (other j)
    have hneg : b.x + u ≤ 0 := by
      have hcj := (c.valid j).2
      rw [hci] at hcj
      dsimp [b,u]
      omega
    refine ⟨u,v,hu,hv,Cell.ext_axis j ?_ ?_ ?_⟩
    · rw [b.tile,Band.side,ite_eq_left hneg]
      exact hci.symm
    · rw [b.normal_coord _ (within_four hu),Band.normal,ite_eq_left hneg]
      dsimp [b,u]
      omega
    · rw [b.tangent_coord _ (within_four hv),Band.tangent,Band.reverse,ite_eq_left hneg]
      change b.y + v = c.coord (other j)
      dsimp [b,v]
      omega
  · let i' := (s.across j).symm i
    have hnext : s.across j i' = i := (s.across j).apply_symm_apply i
    have hwidth : (D i (other j)).val = (D i' (other j)).val := by
      have he := s.width j i' (other j) (other_ne j)
      rw [hnext] at he
      exact congrArg (fun z : ℕ+ => z.val) he
    let y := flip (s.reflect j i') (D i' (other j)).val (center p (other j))
    have hy : 8*(p.r : ℤ) ≤ y ∧ y + 8*p.r < (D i' (other j)).val := by
      dsimp only [y]
      unfold flip
      split_ifs <;> omega
    have hi' := hs i' j
    let b : Band s j (4*p.r) :=
      { i := i'
        x := (center p j : ℤ) + 1
        y := y
        lower := by omega
        upper := by rw [hnext]; omega
        span := by omega
        bottom := by omega
        top := by omega }
    refine ⟨j,b,?_⟩
    intro c hci hc
    let u : ℤ := c.coord j - center p j
    let v : ℤ := flip (s.reflect j i') (D i' (other j)).val (c.coord (other j)) - y
    have hu : Within p.r u := center_diff p hc j
    have hv : Within p.r v := by
      have hv₀ := center_diff p hc (other j)
      unfold Within at *
      dsimp only [v,y]
      unfold flip
      split_ifs <;> omega
    have hpos : ¬b.x + u ≤ 0 := by
      have hcj := (c.valid j).1
      dsimp [b,u]
      omega
    refine ⟨u,v,hu,hv,Cell.ext_axis j ?_ ?_ ?_⟩
    · rw [b.tile,Band.side,ite_eq_right hpos]
      exact hnext.trans hci.symm
    · rw [b.normal_coord _ (within_four hu),Band.normal,ite_eq_right hpos]
      dsimp [b,u]
      omega
    · rw [b.tangent_coord _ (within_four hv),Band.tangent,Band.reverse,ite_eq_right hpos]
      change flip (s.reflect j i') (D i' (other j)).val (y + v) = c.coord (other j)
      have he : y + v = flip (s.reflect j i') (D i' (other j)).val (c.coord (other j)) := by
        dsimp only [v]
        omega
      rw [he,flip_involutive]

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end

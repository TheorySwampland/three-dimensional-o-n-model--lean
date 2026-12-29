module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Band

/-! Inside an unfolded band all normal bonds run forwards. A
transverse bond runs in reverse exactly on a reflected half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

open StatisticalMechanics PhaseDiagram


namespace Band

variable {I : Type} {D : Shape I} {s : Gluing D} {j : Fin 2} {n : ℕ} (b : Band s j n)

theorem normal_step {u v : ℤ} (hu : Within n u) (hu' : Within n (u+1)) (hv : Within n v) :
    s.step j (b.cell u v) = b.cell (u+1) v := by
  by_cases he : b.x+u = 0
  · rw [s.step_outer ((b.last_iff v hu).mpr he)]
    have hlo : b.x+u ≤ 0 := he.le
    have hhi : ¬b.x+(u+1) ≤ 0 := by omega
    refine Cell.ext_axis j ?_ ?_ ?_
    · change s.across j (b.side u) = b.side (u+1)
      simp [side,hlo,hhi]
    · rw [b.normal_coord v hu']
      simp only [Gluing.cross,ite_true,normal,ite_eq_right hhi]
      omega
    · rw [b.tangent_coord _ hv]
      simp only [Gluing.cross,ite_eq_right (other_ne j),b.tile,b.tangent_coord _ hv]
      simp [tangent,side,reverse,hlo,hhi,flip]
  have hlt := lt_of_not_ge (mt (b.last_iff v hu).mp he)
  obtain ⟨ht,hc⟩ := s.step_inner hlt
  have hi : b.x+u ≤ 0 ↔ b.x+(u+1) ≤ 0 := by omega
  refine Cell.ext_axis j ?_ ?_ ?_
  · rw [ht,b.tile,b.tile]
    exact if_congr hi rfl rfl
  · rw [hc,Function.update_self,b.normal_coord v hu,b.normal_coord v hu']
    unfold normal
    rw [if_congr hi rfl rfl]
    split_ifs <;> omega
  rw [hc,Function.update_of_ne (other_ne j),b.tangent_coord _ hv,b.tangent_coord _ hv]
  have hr : b.reverse u = b.reverse (u+1) := if_congr hi rfl rfl
  rw [tangent,tangent,hr]

theorem tangent_step (u : ℤ) {v : ℤ} (hv : Within n v) (hv' : Within n (v+1)) :
    if b.reverse u then s.step (other j) (b.cell u (v+1)) = b.cell u v
    else s.step (other j) (b.cell u v) = b.cell u (v+1) := by
  have h : ∀ y z : ℤ, Within n y → Within n z →
      b.tangent u y + 1 = b.tangent u z →
      s.step (other j) (b.cell u y) = b.cell u z := by
    intro y z hy hz he
    obtain ⟨ht,hc⟩ := s.step_inner (b.tangent_inner u hy)
    refine Cell.ext_axis j ht ?_ ?_
    · rw [hc,Function.update_of_ne (other_ne j).symm]
      simp only [cell,Cell.wrap,ite_true]
    rw [hc,Function.update_self,b.tangent_coord _ hy,b.tangent_coord _ hz]
    exact he
  split_ifs with hr
  · apply h _ _ hv' hv
    simp only [tangent,flip,ite_eq_left hr]
    omega
  apply h _ _ hv hv'
  simp only [tangent,flip,ite_eq_right hr]
  omega

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end

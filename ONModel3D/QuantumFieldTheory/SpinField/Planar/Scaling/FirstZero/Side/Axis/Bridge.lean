module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Definition

/-! Two probability bumps lie on opposite sides of the zero-coordinate
plane through the given point. They share a strict positive gap in
the next coordinate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side

open Critical Collision QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isUnitBumpAt_unitBumpTest)

private theorem narrow (x : Point 2) :
    ∃ u : RealTest, Window u ∧ u ≠ 0 ∧
      ∀ y, u y ≠ 0 → ∀ i : Fin 3, |y i - x i| ≤ 1/4 := by
  have hb := isUnitBumpAt_unitBumpTest x (1/4) (by norm_num)
  refine ⟨_, ⟨hb.hasCompactSupport, hb.nonneg⟩, ?_, ?_⟩
  · intro he
    have hm := hb.mass
    rw [he] at hm
    simp at hm
  intro y hy i
  have hd := Metric.mem_closedBall.mp (hb.support hy)
  rw [dist_eq_norm] at hd
  exact (norm_le_pi_norm (y - x) i).trans hd

theorem bridge (x : Point 2) :
    ∃ u v : RealTest, Above x 0 u ∧ Above x 1 u ∧ Below x 0 v ∧ Above x 1 v ∧ u ≠ 0 ∧ v ≠ 0 := by
  obtain ⟨u,hu,hnu,du⟩ := narrow (x + 1)
  obtain ⟨v,hv,hnv,dv⟩ := narrow (x + ![-1,1,0])
  have hp (i : Fin 3) : Above x i u := by
    refine ⟨hu, x i + 1/2, by linarith, fun y hy => ?_⟩
    have he := (abs_le.mp (du y hy i)).1
    simp only [Pi.add_apply, Pi.one_apply] at he
    linarith only [he]
  refine ⟨u,v,hp 0,hp 1,⟨hv, x 0 - 1/2, by linarith, ?_⟩,
    ⟨hv, x 1 + 1/2, by linarith, ?_⟩,hnu,hnv⟩
  · intro y hy
    have he := (abs_le.mp (dv y hy 0)).2
    simp only [Pi.add_apply, Matrix.cons_val_zero] at he
    linarith only [he]
  · intro y hy
    have he := (abs_le.mp (dv y hy 1)).1
    simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at he
    linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side

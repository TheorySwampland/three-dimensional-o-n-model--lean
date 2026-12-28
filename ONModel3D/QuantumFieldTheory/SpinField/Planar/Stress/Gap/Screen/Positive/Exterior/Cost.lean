module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Exterior.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-! A bounded twist controls the cost of retaining the exterior of a translated cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Exterior

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {D : Finset Site} {L : ℕ} {y : Site}

private theorem outer_cross (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 5 ≤ L → ∀ (D : Finset Site) (y : Site),
      Angle.UniformCross (outer D y L) (far D y L) (move y (cubeWall (4*L+1))) C := by
  obtain ⟨C,hC,h⟩ := Angle.uniformCross_ratio ht (a := 5) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro L hL D y
  have hl : (5 : ℝ) ≤ L := by exact_mod_cast hL
  have hs (x) (hx : x ∈ move y (cubeWall (4*L+1))) : ‖x-y‖ ≤ 5 * (L:ℝ) := by
    have hx' : x-y ∈ cubeWall (4*L+1) := (mem_move y _).mp (by simpa using hx)
    have h' := Critical.mem_box_norm.mp (Finset.mem_sdiff.mp hx').1
    push_cast at h'
    linarith
  refine Angle.uniformCross_swap (h L hl y _ _ _ hs ?_)
  intro x hx z hz
  have he : z-y ∉ box (8*L) := by
    intro h'
    exact (Finset.mem_sdiff.mp hz).2 (by simpa using (mem_move y _).mpr h')
  have hf : ((8*L : ℕ) : ℝ) < ‖z-y‖ :=
    lt_of_not_ge (fun h' => he (Critical.mem_box_norm.mpr h'))
  push_cast at hf
  have ha := norm_add_le (z-x) (x-y)
  rw [sub_add_sub_cancel] at ha
  linarith [hs x hx]

theorem outer_cost (ht : Current.BoundedTwist) :
    ∃ A : ℝ, 0 < A ∧ ∀ L : ℕ, 5 ≤ L → ∀ (D : Finset Site) (y : Site),
      Cost betaChi (outer D y L) (far D y L) (move y (cubeWall (4*L+1))) A := by
  obtain ⟨C,_,h⟩ := outer_cross ht
  exact ⟨Real.exp (2*C), Real.exp_pos _, fun L hL D y =>
    (h L hL D y).cost (outer_disjoint D y (by omega))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Exterior
end

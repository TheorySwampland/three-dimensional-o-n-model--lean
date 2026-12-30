module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Pulse.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Rotated

/-! Choose the mesh and its depth once for a whole family of heated laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter

/-- A family of shell estimates supplies the remaining input for the comparison
of adjacent meshes. Both the design and its constant are uniform in the law. -/
theorem settled_of_shellAverage (ht : Current.BoundedTwist) (S : LatticeFamily)
    (K : Set (FieldLaw 2)) (hs : Detect.Mesh.Root.Block.ShellAverage) :
    ∃ (d : Design) (H : ℝ), 0 ≤ H ∧ d.Settled S K H 0 1 := by
  obtain ⟨ξ,γ,hξ,hγ,h⟩ := settled_of_twist ht S K
  obtain ⟨η,hη,c,hc,C,_,hg⟩ := Length.Remote.growth ht
  have hr := Detect.Mesh.Root.Pulse.residualFamily ht hη hc hg
  obtain ⟨m,D,hm,hD,hDm,hl⟩ := Detect.Mesh.Root.Block.localEstimate hη hc hg hs hr hξ
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 4).and hl).exists
  have hk₀ : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  obtain ⟨θ,hθ,hθ'⟩ := hk' hk₀
  let d : Design := ⟨k,hk₀,D,1,1,2/γ,one_pos,one_pos,by norm_num,by positivity⟩
  refine ⟨d,h d hk hD hDm (by linarith only [hm]) hθ hθ' ?_⟩
  change 1 < 2 / γ * γ
  rw [div_mul_cancel₀ _ hγ.ne']
  exact one_lt_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

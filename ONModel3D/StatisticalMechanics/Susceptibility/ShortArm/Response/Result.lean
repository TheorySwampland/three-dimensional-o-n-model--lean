module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response.Nonnegative
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response.Transfer
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Julia.Result

/-! Boundary comparison for the normalized spin response. The real
displacement of the evaluation point produces a complex perturbation
of the Gibbs weight and only its partition function must be nonzero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response

open Filter LeeYang

variable {I : Type*} [Fintype I] {N : ℕ+} {a : Fin N}
    {u v w : Axis I N → ℝ} {H : (I → Spin N) → ℝ}

theorem compare (had : Admits a H) (hu : u ∈ causal I a) (hv : v ∈ causal I a)
    (hw : w ∈ causal I a) (hZ : Z H (signal a (u-v)) ≠ 0) :
    ‖avg H (signal a (u-v)) (signal a w) - avg H 0 (signal a w)‖ ^ 2 ≤
      (curve H 0 (signal a w) (signal a (u+v))).re *
        (curve H (signal a (u-v)) (signal a w) (signal a (u+v))).re := by
  obtain ⟨hH,x,P,B,r,_,hp,hr⟩ := had
  have he : (u+v) none = 0 := by simp [hu.1,hv.1]
  have hz : (u-v) none = 0 := by simp [hu.1,hv.1]
  refine (endpoint_zero hr hH hw.1 he).transfer (endpoint hr hw.1 he hz hZ) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn hx hy
  exact Julia.compare (hp n hn).1 (hp n hn).2 hu hv hw (add_sub_assoc x u v).symm hx hy

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response
end

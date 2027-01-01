module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Gram

/-! Translation preserves the ordinary square norm of every compact table, giving a bound for its reflected Hankel sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth

open Critical QFTInfra.Foundation Stress
open Critical.Interaction (Kernel Conformal)
open Multiple.Expansion.Window
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror
  coordinateFieldMirror_reflect_apply shiftProbe shiftProbe_apply)
open Filter MeasureTheory Finset
open scoped RealInnerProductSpace Classical Topology

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Shear.Net (Space)
open Shear.Net.Window (raw inner_raw)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

variable (hm : Collision.HasProducts Q) (hr : RepresentsCompactMoments Q K)
    (hk : Conformal K Δ)

open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)
variable {ι : Type} [Fintype ι] (A : Table ι)

include hm hr hk

theorem fixed (ha : A.compact) (t : ℝ) :
    ‖(A.map (later t)).ordinary hm‖ = ‖A.ordinary hm‖ := by
  have he : ⟪(A.map (later t)).ordinary hm,(A.map (later t)).ordinary hm⟫ =
      ⟪A.ordinary hm,A.ordinary hm⟫ := by
    simp only [Table.ordinary,Table.map,sum_inner]
    simp only [inner_sum,real_inner_smul_left,
      real_inner_smul_right]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [paired hm hr hk (ha i) (ha j)]
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem spectral (hp : PlanePositive Q) (ha : ∀ i j, Half ((A.term i).f j)) :
    Spectral (gram Q A) := by
  intro k _
  refine ⟨hankel hm hr hk A hp ha k,‖(A.map mirror).ordinary hm‖ * ‖A.ordinary hm‖,fun j => ?_⟩
  rw [gram_inner hm]
  exact (abs_real_inner_le_norm _ _).trans_eq (congrArg (_ * ·)
    (fixed hm hr hk A (fun i j => (ha i j).1) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth
end

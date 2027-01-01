module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Kernel

/-! Reindex the physical kernel, the colors and all positions by the same permutation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment

open MeasureTheory Filter QFTInfra.Foundation
open Critical (RealTest componentTest)
open Critical.Interaction (Kernel)
open scoped Topology Classical

variable {K : Kernel 2} {μ : FieldLaw 2} {n : ℕ}

def Exchangeable (K : Kernel 2) : Prop :=
  ∀ n (σ : Equiv.Perm (Fin n)) (c : Fin n → Fin 2) (x : Config 2 n),
    K n (c ∘ σ) (x ∘ σ) = K n c x

theorem mixed_permute (h : Exchangeable K) (f : Fin n → SpinTest 2)
    (σ : Equiv.Perm (Fin n)) : mixed K (f ∘ σ) = mixed K f := by
  let e : Equiv.Perm (Fin n → Fin 2) :=
    ⟨fun c => c ∘ σ,fun c => c ∘ σ.symm,
      fun c => by funext i; simp,fun c => by funext i; simp⟩
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Point 2) σ.symm
  have hm : MeasurePreserving E := volume_measurePreserving_piCongrLeft _ _
  have he (x : Config 2 n) : E x = x ∘ σ := by
    funext i
    have hi : E x (σ.symm (σ i)) = x (σ i) :=
      Equiv.piCongrLeft_apply_apply (fun _ : Fin n => Point 2) σ.symm x (σ i)
    rw [Equiv.symm_apply_apply] at hi
    exact hi
  unfold mixed
  symm
  refine Fintype.sum_equiv e _ _ fun c => ?_
  symm
  rw [← hm.integral_comp' (g := density K (f ∘ σ) (e c))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change density K (f ∘ σ) (c ∘ σ) (E x) = _
  rw [he]
  exact congrArg₂ (· * ·) (h n σ c x) (Equiv.prod_comp σ fun i => f i (x i) (c i))

theorem field_permute (μ : FieldLaw 2) (f : Fin n → SpinTest 2)
    (σ : Equiv.Perm (Fin n)) : mixedMoment μ (f ∘ σ) = mixedMoment μ f :=
  integral_congr_ae (Eventually.of_forall fun ω => Equiv.prod_comp σ fun i => ω (f i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment
end

module

public import ONModel3D.StatisticalMechanics.CenterPlane.Reflection
public import ONModel3D.StatisticalMechanics.CenterPlane.Geometry
public import ONModel3D.StatisticalMechanics.CenterPlane.Projection

/-! Reflection fixes every event observed on the central plane. The
conditional means of a reading and its reflected copy therefore agree,
as in center-plane/short.md, lines 7 and 46–61. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal)

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)}

def flip (k : Fin 3) (σ : SpinConfiguration N) : SpinConfiguration N :=
  σ ∘ axisReflection k 0

theorem continuous_flip (k : Fin 3) : Continuous (flip (N := N) k) :=
  continuous_pi fun x => continuous_apply (axisReflection k 0 x)

theorem flip_flip (k : Fin 3) (σ : SpinConfiguration N) : flip k (flip k σ) = σ := by
  have hi : Function.Involutive (axisReflection k 0) := by
    rw [← Normal.axis_mirror]
    exact (Normal.axis k).mirror_involutive 0
  exact funext fun x => congrArg σ (hi x)

theorem flip_plane (k : Fin 3) (σ : SpinConfiguration N) {x : Site} (hx : x ∈ plane k) :
    flip k σ x = σ x := by
  change x k = 0 at hx
  have he : axisReflection k 0 x = x := by
    rw [axisReflection, show 0 - x k = x k by rw [hx, sub_zero], Function.update_eq_self]
  exact congrArg σ he

def reflected (k : Fin 3) (F : C(SpinConfiguration N, ℝ)) : C(SpinConfiguration N, ℝ) :=
  F.comp ⟨flip k, continuous_flip k⟩

theorem reflected_apply (k : Fin 3) (F : C(SpinConfiguration N, ℝ)) (σ : SpinConfiguration N) :
    reflected k F σ = F (flip k σ) := rfl

theorem reflected_reflected (k : Fin 3) (F : C(SpinConfiguration N, ℝ)) :
    reflected k (reflected k F) = F := by
  ext σ
  rw [reflected_apply, reflected_apply, flip_flip]

variable {k : Fin 3}

theorem depends_reflected_half {F : C(SpinConfiguration N, ℝ)}
    (hF : DependsOn (⇑F) {x : Site | 0 ≤ x k}) :
    DependsOn (⇑(reflected k F)) {x : Site | x k ≤ 0} := by
  intro σ τ he
  apply hF
  intro x hx
  apply he
  change axisReflection k 0 x k ≤ 0
  simpa only [axisReflection, Function.update_self, zero_sub, neg_nonpos] using
    (show 0 ≤ x k from hx)

theorem Reflects.condExp_reflected (hr : Reflects k μ) (F : C(SpinConfiguration N, ℝ)) :
    μ.toMeasure[⇑(reflected k F) | observed N (plane k)] =ᵐ[μ.toMeasure]
      μ.toMeasure[⇑F | observed N (plane k)] := by
  have hp : MeasurePreserving (flip k) μ.toMeasure μ.toMeasure := hr
  have hemb : MeasurableEmbedding (flip (N := N) k) :=
    (continuous_flip k).measurableEmbedding (Function.LeftInverse.injective (flip_flip k))
  refine (ae_eq_condExp_of_forall_setIntegral_eq (observed_le N (plane k))
    ((reflected k F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  intro E hE _
  have he : flip k ⁻¹' E = E := Set.ext fun σ => hE.2 _ _ (fun _ hx => flip_plane k σ hx)
  rw [setIntegral_condExp (observed_le N (plane k))
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) hE]
  have hi := hp.setIntegral_preimage_emb hemb F E
  rw [he] at hi
  exact hi.symm

theorem Reflects.condExp_swap (hr : Reflects k μ) (F G : C(SpinConfiguration N, ℝ)) :
    μ.toMeasure[⇑(F * reflected k G) | observed N (plane k)] =ᵐ[μ.toMeasure]
      μ.toMeasure[⇑(G * reflected k F) | observed N (plane k)] := by
  have he : reflected k (G * reflected k F) = F * reflected k G := by
    ext σ
    simp only [reflected_apply, ContinuousMap.mul_apply, flip_flip, mul_comm]
  rw [← he]
  exact hr.condExp_reflected _

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end

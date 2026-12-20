module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Empirical
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Pure
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.FaceAverage

/-! A cluster point of the simultaneous translates has translation
invariant barycenters along the two tangential axes. The face average
is uniform in the two input Gibbs laws, os/vector/surface.md, lines 42–52. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram LayerChain

variable {N : ℕ+} {β : ℝ} {k : Fin 3}
    {u v : ℕ → State N β} {π : ProbabilityMeasure (State N β × State N β)}
    {ρ : ProbabilityMeasure (SpinConfiguration N)}

def movePair (x : Site) (p : State N β × State N β) : State N β × State N β :=
  (moved x p.1,moved x p.2)

theorem continuous_movePair (x : Site) :
    Continuous (movePair (N := N) (β := β) x) :=
  ((continuous_moved _).comp continuous_fst).prodMk ((continuous_moved _).comp continuous_snd)

theorem moved_add (a x : Site) (μ : State N β) :
    moved a (moved x μ) = moved (a+x) μ := by
  apply Subtype.ext
  simp only [moved,translate_add,add_comm x a]

theorem invariant_pair (hc : MapClusterPt π atTop (fun L => empirical k L (u L) (v L)))
    {a : Site} (ha : a k = 0) (F : C(State N β × State N β,ℝ)) :
    (∫ z, F (movePair a z) ∂π.toMeasure) = ∫ z, F z ∂π.toMeasure := by
  let G := F.comp (⟨movePair a,continuous_movePair a⟩ : C(State N β × State N β,_))
  let d (ρ : ProbabilityMeasure (State N β × State N β)) :=
    (∫ z, G z ∂ρ.toMeasure) - ∫ z, F z ∂ρ.toMeasure
  have hd : Continuous d := (ProbabilityMeasure.continuous_integral_continuousMap G).sub
    (ProbabilityMeasure.continuous_integral_continuousMap F)
  let f (n : ℕ) (x : Site) := F (moved x (u n),moved x (v n))
  have hf (n x) : |f n x| ≤ ‖F‖ := by
    rw [← Real.norm_eq_abs]
    exact F.norm_coe_le_norm _
  have h : Tendsto (fun L => d (empirical k L (u L) (v L))) atTop (𝓝 0) := by
    refine (tendsto_face_difference ha hf).congr fun n => ?_
    unfold d
    rw [integral_empirical k n _ _ G.continuous,integral_empirical k n _ _ F.continuous]
    simp only [G,ContinuousMap.comp_apply,ContinuousMap.coe_mk,movePair,moved_add,f,sub_div]
  have he : d π = 0 :=
    eq_of_nhds_neBot ((hc.continuousAt_comp hd.continuousAt).clusterPt.mono h)
  exact sub_eq_zero.mp he

theorem invariant_barycenter
    (hc : MapClusterPt π atTop (fun L => empirical k L (u L) (v L)))
    {P : State N β × State N β → ProbabilityMeasure (SpinConfiguration N)}
    (hp : Continuous P) (he : ∀ x z, P (movePair x z) = translate x (P z))
    {a : Site} (ha : a k = 0) :
    translate a (mixture P (measurable_event_of_continuous hp) π) =
      mixture P (measurable_event_of_continuous hp) π := by
  apply ext_of_observe
  intro S F
  let f := observe F
  let G : C(State N β × State N β,ℝ) :=
    ⟨fun z => ∫ σ, f σ ∂(P z).toMeasure,
      (ProbabilityMeasure.continuous_integral_continuousMap f).comp hp⟩
  have h := invariant_pair hc ha G
  simp only [G,ContinuousMap.coe_mk,he,integral_translate _ _ f.continuous] at h
  rw [integral_translate _ _ f.continuous,
    integral_mixture _ π (F := fun σ => f (shift a σ)) (f.continuous.comp (continuous_shift a)),
    integral_mixture _ π f.continuous]
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end

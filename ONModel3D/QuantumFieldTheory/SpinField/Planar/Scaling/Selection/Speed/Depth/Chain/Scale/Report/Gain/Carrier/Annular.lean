module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Model

/-! Uniform separation for a terminal sensor tested only on the
observed annulus. No local test is required on the hidden center. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Critical MeasureTheory ProbabilityTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Gap.Report (error)
open Recovery.Layer.Band
open Recovery.Letter (Word Sensor Model)
open scoped ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {E U V A : Type} [MeasurableSpace E] [MeasurableSpace U] [MeasurableSpace V]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty U] [Nonempty V]
    {ν : ProbabilityMeasure Ω} {μ : Measure E} [IsProbabilityMeasure μ] {m n : ℕ}
    {x : E → U} {z : E → V} {R : E → Word A n}

private noncomputable def realize (hν : IsFreeBoundaryState betaChi ν)
    (T : Model ν μ x z R m 1) (hx : Measurable x) (hz : Measurable z) (hR : Measurable R) :
    Realization Ω μ x z R m n 1 := by
  have : IsProbabilityMeasure (μ.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  exact {
    posterior := T.sensor.posterior ν n
    markov := inferInstance
    world := T.sensor.world (domain n)
    left := T.left
    right := T.right
    left_markov := T.joint.left_markov
    right_markov := T.joint.right_markov
    joint := .of_forall (T.joint.conditional hx hz hR)
    endpoints := .of_forall (T.endpoints hν)
    measurable := fun v _ => T.sensor.measurable_score n (domain n) v
    product := fun S _ _ => by
      rw [one_pow]
      exact (le_abs_self _).trans ((T.sensor.score_product n (domain n) S).mean _)
  }

private theorem pay (hν : IsFreeBoundaryState betaChi ν)
    (T : Model ν μ x z R m 1) (hx : Measurable x) (hz : Measurable z) (hR : Measurable R)
    (h : m+16 ≤ n) {ε C : ℝ} (hε : 0 < ε) (hc : Probe.Uniform ε C)
    (hp : ∀ S : Finset Site, S ⊆ domain n \ box (m+3) →
      (S : Set Site).Pairwise (fun i j => 64 < ‖i-j‖) →
      (∫ p, ∏ v ∈ S, (T.sensor.world (domain n \ box (m+3)) p.1).score v p.2
        ∂μ.map R ⊗ₘ T.sensor.posterior ν n) ≤ ε^S.card) :
    let M := realize hν T hx hz hR
    ∃ W, Probe.Reserve (μ.map R ⊗ₘ M.posterior) M.score (rim n) (depth m n) C W := by
  intro M
  have : IsProbabilityMeasure (μ.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  let := M.markov
  have hs := M.samples one_pos
  refine rim_reserve h hε hc M.score hs.measurable hs.range ?_
  intro S hd hS
  by_cases hsub : S ⊆ domain n
  · have hD : S ⊆ domain n \ box (m+3) :=
      fun i hi => Finset.mem_sdiff.mpr ⟨hsub hi,Finset.disjoint_left.mp hd hi⟩
    refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun p => ?_))) (hp S hD hS)
    refine Finset.prod_congr rfl fun i hi => ?_
    change (if i ∈ domain n then (T.sensor.world (domain n) p.1).score i p.2 else 0) = _
    rw [ite_eq_left (hsub hi),T.sensor.world_score (hsub hi),T.sensor.world_score (hD hi)]
  obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp hsub
  have he (p : Word A n × Ω) : ∏ i ∈ S, M.score i p = 0 :=
    Finset.prod_eq_zero hv (ite_eq_right hv')
  simp only [he,integral_zero]
  exact pow_nonneg hε.le _

theorem annular (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
    ∀ {E U V A : Type} [MeasurableSpace E] [MeasurableSpace U] [MeasurableSpace V]
      [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty U] [Nonempty V]
      {μ : Measure E} [IsProbabilityMeasure μ] {m n : ℕ}
      {x : E → U} {z : E → V} {R : E → Word A n} (T : Model ν μ x z R m 1),
      Measurable x → Measurable z → Measurable R →
      T.sensor.Small n (domain n \ box (m+3)) δ →
      error μ x z R ≤ C * (1+(n:ℝ))^2 * Real.exp (-(c*((n:ℝ)-m))) := by
  obtain ⟨ε,C,hε,hC,hc⟩ := Probe.uniform
  obtain ⟨δ,hδ,hp⟩ := Sensor.product hν ht hε
  refine ⟨δ,prefactor C,rate,hδ,prefactor_pos hC,rate_pos,?_⟩
  intro E U V A _ _ _ _ _ _ _ _ _ _ μ _ m n x z R T hx hz hR hs
  rcases lt_or_ge n (m+16) with h|h
  · exact (error_le_one _ _ _ hR).trans (short hC h)
  have : IsProbabilityMeasure (μ.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  obtain ⟨W,hW⟩ := pay hν T hx hz hR h hε hc (hp (T.joint.records hx hz hR) hs)
  exact ((realize hν T hx hz hR).average hx hz hR h hW).trans (long hC h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

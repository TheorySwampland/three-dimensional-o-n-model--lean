module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Channel
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Definition
import ONModel3D.StatisticalMechanics.Stiffness.Predict.Polar

/-! Product densities on the replica stack. Each coordinate may have a
different law after conditioning on the readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory Function Set Transport
open Linear (replica)

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => (ι → ℝ)

omit [Fintype ι] in
/-- Stacking a product with density commutes with reweighting by the product
of the coordinate densities. -/
theorem map_uncurry_density {μ ν : κ → Measure E} [∀ a, SigmaFinite (μ a)]
    [∀ a, SigmaFinite (ν a)] {f : κ → E → ENNReal} (hf : ∀ a, AEMeasurable (f a) (μ a))
    (he : ∀ a, ν a = (μ a).withDensity (f a)) :
    (Measure.pi ν).map uncurry =
      ((Measure.pi μ).map uncurry).withDensity (fun x => ∏ a, f a (replica x a)) := by
  let F (a : κ) := (hf a).mk (f a)
  have hF (a : κ) : Measurable (F a) := (hf a).measurable_mk
  have hν (a : κ) : ν a = (μ a).withDensity (F a) :=
    (he a).trans (withDensity_congr_ae (hf a).ae_eq_mk)
  have hfin : ∀ a, SigmaFinite ((μ a).withDensity (F a)) := by
    intro a
    rw [← hν]
    infer_instance
  have hp : Measure.pi ν = (Measure.pi μ).withDensity (fun y => ∏ a, f a (y a)) := by
    rw [show ν = fun a => (μ a).withDensity (F a) from funext hν,
      Stiffness.Predict.pi_withDensity hF]
    refine withDensity_congr_ae ?_
    have ha : ∀ᵐ y ∂Measure.pi μ, ∀ a, F a (y a) = f a (y a) :=
      ae_all_iff.mpr fun a => (Measure.quasiMeasurePreserving_eval μ a).ae (hf a).ae_eq_mk.symm
    exact ha.mono fun y hy => Finset.prod_congr rfl fun a _ => hy a
  have hm : MeasurableEmbedding (@uncurry κ ι ℝ) :=
    (MeasurableEquiv.curry κ ι ℝ).symm.measurableEmbedding
  ext S hS
  rw [hp, Measure.map_apply hm.measurable hS, withDensity_apply _ (hm.measurable hS),
    withDensity_apply _ hS, Measure.restrict_map hm.measurable hS, hm.lintegral_map]
  rfl

theorem volume_uncurry (κ ι : Type) [Fintype κ] [Fintype ι] :
    (volume : Measure (κ → ι → ℝ)).map uncurry = volume := by
  rw [volume_pi (ι := κ × ι)]
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hS : (@uncurry κ ι ℝ) ⁻¹' univ.pi s =
      univ.pi (fun a => univ.pi fun i => s (a, i)) := by
    ext x
    simp only [mem_preimage, mem_pi, mem_univ, true_implies, Prod.forall, uncurry_apply_pair]
  rw [Measure.map_apply measurable_uncurry (MeasurableSet.univ_pi hs), hS, volume_pi,
    Measure.pi_pi, Fintype.prod_prod_type]
  simp_rw [volume_pi, Measure.pi_pi]

theorem volume_stack (κ : Type) [Fintype κ] (d : E) :
    (Measure.pi fun _ : κ => volume.restrict (Icc 0 d)).map uncurry =
      volume.restrict (Icc 0 (fun p : κ × ι => d p.2)) := by
  have he : (@uncurry κ ι ℝ) ⁻¹' Icc 0 (fun p : κ × ι => d p.2) =
      univ.pi fun _ => Icc 0 d := by
    ext x
    simp only [mem_preimage, mem_pi, mem_univ, true_implies, mem_Icc, Pi.le_def,
      Prod.forall, Pi.zero_apply, uncurry_apply_pair, forall_and]
  rw [← volume_uncurry κ ι, Measure.restrict_map measurable_uncurry measurableSet_Icc,
    he, volume_pi (ι := κ), Measure.restrict_pi_pi]

theorem stack_density {d : E} (κ : Type) [Fintype κ] {f : Option κ → E → ℝ}
    {ν : Option κ → Measure E} [∀ a, IsProbabilityMeasure (ν a)]
    (hp : ∀ a, HasDensity (Icc 0 d) (f a) (ν a)) :
    HasDensity (Icc (0 : Stack κ ι) (fun p => d p.2))
      (fun w => ∏ a, f a (replica w a)) ((Measure.pi ν).map uncurry) := by
  let K := Icc (0 : Stack κ ι) (fun p => d p.2)
  have hx {w : Stack κ ι} (hw : w ∈ K) (a : Option κ) : replica w a ∈ Icc 0 d :=
    ⟨fun i => hw.1 (a, i), fun i => hw.2 (a, i)⟩
  refine ⟨continuousOn_finsetProd _ (fun a _ => (hp a).continuousOn.comp
    (continuous_replica _).continuousOn (fun _ h => hx h a)),
    fun w hw => Finset.prod_pos fun a _ => (hp a).pos _ (hx hw a), ?_⟩
  rw [map_uncurry_density (μ := fun _ => volume.restrict (Icc 0 d))
      (f := fun a x => ENNReal.ofReal (f a x))
      (fun a => ((hp a).continuousOn.aemeasurable measurableSet_Icc).ennreal_ofReal)
      (fun a => (hp a).eq), volume_stack]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with w hw
  exact (ENNReal.ofReal_prod_of_nonneg (fun a _ => ((hp a).pos _ (hx hw a)).le)).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end

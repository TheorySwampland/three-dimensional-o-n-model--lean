module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Information.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Wall
import all ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Record

/-!
# Information and bounded tests for the exterior resampling coupling
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Predict

open Critical NonGaussian MeasureTheory ProbabilityTheory InformationTheory StatisticalMechanics
open StatisticalMechanics.LayerBridge
open scoped ENNReal ProbabilityTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r t : ℕ}

open Layer Layer.Information

abbrev pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (r t : ℕ) :=
  Exterior.joint betaChi (box (t-1)) (box r) ν

theorem pair_fst (ν : ProbabilityMeasure (SpinConfiguration 2)) (r t : ℕ) :
    (pair ν r t).fst = ν.toMeasure := by
  have hr := (Exterior.continuous_read (N := 2) (box r)).measurable
  rw [pair, Exterior.joint, Measure.fst, Measure.map_map measurable_fst
    (measurable_id.prodMap hr)]
  exact Measure.fst_compProd ν.toMeasure (specification 2 betaChi (box (t-1)))

theorem pair_info (hν : IsFreeBoundaryState betaChi ν) (hr : r < t) :
    klDiv (pair ν r t) (ν.toMeasure.prod (ν.toMeasure.map (Exterior.read (box r)))) =
      info r t ν := by
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  have hg := free_isGibbs hν
  have hu := (gibbs_iff_specification betaChi ν).mp hg (box (t-1))
  have hs : box r ⊆ box (t-1) := Cut.box_subset (by omega)
  have hl := continuous_likelihood ν r t τ
  have hp : ∀ p, 0 < likelihood ν r t τ p := fun _ => Exterior.ratio_pos _ _ _ _ _
  change klDiv (pair ν r t) (Exterior.independent (box r) ν) = _
  rw [pair, Exterior.klDiv_eq_log (Exterior.continuous_ratio _ _ _ _) (Exterior.ratio_pos _ _ _ _)
    (Exterior.joint_density (resamplesWindow_of_gibbs hg _) hs),
    info, Exterior.information, Exterior.klDiv_eq_log hl hp (wall_density hν hr τ),
    ← Exterior.map_record (box r) hu (continuous_record t).measurable (record_exterior t),
    integral_map ((continuous_record t).measurable.prodMap measurable_id).aemeasurable
      (hl.log fun p => (hp p).ne').aestronglyMeasurable]
  exact congrArg ENNReal.ofReal (integral_congr_ae (.of_forall fun p =>
    congrArg Real.log (likelihood_record ν hr τ p.1 p.2).symm))

theorem pair_represents (ν : ProbabilityMeasure (SpinConfiguration 2)) (r t : ℕ)
    (τ : SpinConfiguration 2) {X : Observable} (hm : Measurable X)
    (hs : DependsOn X (box r : Set Site)) (hb : ∀ σ, |X σ| ≤ 1) :
    Represents (pair ν r t) ν.toMeasure (X ∘ fillRegion (box r) τ) (wall t X) := by
  intro H hH
  have hX : Gap.Report.Test X 1 := ⟨hm,hb⟩
  have hf := hX.comp (continuous_fill (box r) τ).measurable
  have hr := (Exterior.continuous_read (N := 2) (box r)).measurable
  have hu := hH.paired hf
  have hv : Gap.Report.Test (fun p : SpinConfiguration 2 × SpinConfiguration 2 =>
      H p.1 * X (fillRegion (box r) τ (Exterior.read (box r) p.2))) (2*1) :=
    hu.comp (measurable_id.prodMap hr)
  rw [pair, Exterior.joint, integral_map (measurable_id.prodMap hr).aemeasurable
    hu.1.aestronglyMeasurable]
  change (∫ p, H p.1 * X (fillRegion (box r) τ (Exterior.read (box r) p.2))
    ∂ν.toMeasure ⊗ₘ specification 2 betaChi (box (t-1))) = _
  rw [Measure.integral_compProd (hv.integrable _)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change (∫ η, H σ * X (fillRegion (box r) τ (Exterior.read (box r) η))
    ∂(updateLaw betaChi (box (t-1)) σ).toMeasure) = _
  rw [integral_const_mul]
  refine congrArg (H σ * ·) (integral_congr_ae (.of_forall fun η => hs ?_))
  intro x hx
  simp [fillRegion, Exterior.read, show x ∈ box r from hx]

variable {G A D : Type} [MeasurableSpace G] [MeasurableSpace A] [MeasurableSpace D]
    {γ : Measure G} [IsProbabilityMeasure γ] {a : SpinConfiguration 2 → A} {k : A × G → D}

/-- Resampling leaves the observed signal unchanged. The Gaussian
noise does not participate in this equality. -/
theorem joint_record (hν : IsFreeBoundaryState betaChi ν) (r : ℕ)
    (γ : Measure G) [IsProbabilityMeasure γ] (ha : Measurable a)
    (he : DependsOn a (box (t-1) : Set Site)ᶜ) (hk : Measurable k) :
    joint (pair ν r t) γ (fun u => k (a u.1,u.2)) =
      (ν.toMeasure.prod γ).map (fun u => (k (a u.1,u.2), Exterior.read (box r) u.1)) := by
  have hu := (gibbs_iff_specification betaChi ν).mp (free_isGibbs hν) (box (t-1))
  have hr := (Exterior.continuous_read (N := 2) (box r)).measurable
  have h := congrArg (fun ρ : Measure (A × Pattern 2 (box r)) => ρ.prod (γ.map id))
    (Exterior.map_record (box r) hu ha he)
  rw [Measure.map_prod_map _ _ (ha.prodMap measurable_id) measurable_id,
    Measure.map_prod_map _ _ (ha.prodMk hr) measurable_id] at h
  have h' := congrArg (fun ρ : Measure ((A × Pattern 2 (box r)) × G) =>
    ρ.map (observe k)) h
  rw [Measure.map_map (measurable_observe hk) ((ha.prodMap measurable_id).prodMap measurable_id),
    Measure.map_map (measurable_observe hk) ((ha.prodMk hr).prodMap measurable_id)] at h'
  exact h'

def cost (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ)
    (γ : Measure G) (y : SpinConfiguration 2 × G → D) : ℝ≥0∞ :=
  klDiv ((ν.toMeasure.prod γ).map fun u => (y u, Exterior.read (box r) u.1))
    (((ν.toMeasure.prod γ).map y).prod (ν.toMeasure.map (Exterior.read (box r))))

theorem cost_le (hν : IsFreeBoundaryState betaChi ν) (hr : r < t)
    (γ : Measure G) [IsProbabilityMeasure γ] (ha : Measurable a)
    (he : DependsOn a (box (t-1) : Set Site)ᶜ) (hk : Measurable k) :
    cost ν r γ (fun u => k (a u.1,u.2)) ≤ info r t ν := by
  have hy : Measurable (fun u : SpinConfiguration 2 × G => k (a u.1,u.2)) :=
    hk.comp ((ha.comp measurable_fst).prodMk measurable_snd)
  have : Nonempty (SpinConfiguration 2) := nonempty_of_isProbabilityMeasure ν.toMeasure
  have hu := chain (pair ν r t) ν.toMeasure (ν.toMeasure.map (Exterior.read (box r))) γ hy
  rw [pair_info hν hr, joint_record hν r γ ha he hk] at hu
  exact le_trans le_self_add hu

theorem recover_wall (hν : IsFreeBoundaryState betaChi ν) (hr : r < t)
    (γ : Measure G) [IsProbabilityMeasure γ] (ha : Measurable a)
    (he : DependsOn a (box (t-1) : Set Site)ᶜ) (hk : Measurable k)
    {d : ℝ} (hc : (info r t ν).toReal ≤
      (cost ν r γ (fun u => k (a u.1,u.2))).toReal + d^4/8)
    {X : Observable} (hm : Measurable X)
    (hs : DependsOn X (box r : Set Site)) (hb : ∀ σ, |X σ| ≤ 1) :
    ∃ q : D → ℝ, Gap.Report.Test q 1 ∧
      (∫ ω, |wall t X ω - mean γ (fun u => k (a u.1,u.2)) q ω|^2 ∂ν.toMeasure) ≤ d^2 := by
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  have hy : Measurable (fun u : SpinConfiguration 2 × G => k (a u.1,u.2)) :=
    hk.comp ((ha.comp measurable_fst).prodMk measurable_snd)
  have hX : Gap.Report.Test X 1 := ⟨hm,hb⟩
  have hX' : IsBoundedObservable X := ⟨hm,1,hb⟩
  have hY : Gap.Report.Test (wall t X) 1 :=
    ⟨(hX'.gibbsAverage _).1, Report.estimate t hb⟩
  have : Nonempty (SpinConfiguration 2) := ⟨τ⟩
  have : Nonempty (Pattern 2 (box r)) := ⟨Exterior.read (box r) τ⟩
  refine recover (π := ν.toMeasure.map (Exterior.read (box r))) γ hy (pair_fst ν r t)
    (hX.comp (continuous_fill (box r) τ).measurable) hY
    (pair_represents ν r t τ hm hs hb) ?_ ?_
  · rw [pair_info hν hr]
    exact (info_integral hν hr).1
  · rw [pair_info hν hr, joint_record hν r γ ha he hk]
    exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Predict
end

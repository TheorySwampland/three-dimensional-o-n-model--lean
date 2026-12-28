module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Pin

/-! Recover one complete half-table from the public and private reports on its own side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

open Matrix Displacement.Report.Gaussian Posterior.Precision

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable {I W T Z : Type} [Fintype I] [Fintype W] [MeasurableSpace T] [MeasurableSpace Z]
    [StandardBorelSpace T] [Nonempty T] [DecidableEq (I × Fin 2)]
    (μ : Grid.Law) (S U V : Finset Site)
    {A : I × Fin 2 → Observable} {G : W → Observable}

def readout (S U V : Finset Site) (G : W → Observable)
    (f : (Pattern 2 S × (W → ℝ)) × Pattern 2 V → T)
    (p : Precision.Sample (SpinConfiguration 2) W) : T × Pattern 2 U :=
  (f ((read S p.1,Precision.report G p),read V p.1),read U p.1)

omit [Fintype W] [StandardBorelSpace T] [Nonempty T] in
theorem measurable_readout {f : (Pattern 2 S × (W → ℝ)) × Pattern 2 V → T}
    (hG : ∀ i, Measurable (G i)) (hf : Measurable f) :
    Measurable (readout S U V G f) :=
  (hf.comp ((((continuous_read _).measurable.comp measurable_fst).prodMk
    (measurable_report hG)).prodMk ((continuous_read _).measurable.comp measurable_fst))).prodMk
    ((continuous_read _).measurable.comp measurable_fst)

theorem readout_le (hA : ∀ i, Measurable (A i)) (hG : ∀ i, Measurable (G i))
    {M : Matrix (I × Fin 2) W ℝ} (hM : M * Mᵀ = 1)
    {R : SpinConfiguration 2 → W → ℝ} (hR : Measurable R)
    (hr : DependsOn R (V : Set Site)) (ho : ∀ σ, M *ᵥ R σ = 0)
    (ht : ∀ σ, Precision.signal G σ = Mᵀ *ᵥ Precision.signal A σ + R σ)
    {f : (Pattern 2 S × (W → ℝ)) × Pattern 2 V → T} {z : T → Z}
    {g : Z → Pattern 2 S × Noise I}
    (hf : Measurable f) (hz : Measurable z) (hg : Measurable g)
    (h : ∀ p, g (z (f p)) = (p.1.1,M *ᵥ p.1.2)) :
    excess ((μ.toMeasure.prod (Heat.noise W)).map (readout S U V G f)) hz ≤
      trueInfo μ S U V A := by

  classical
  let P : Frame W (I × Fin 2) :=
    ⟨Mᵀ, by rw [transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc M,
      hM, Matrix.one_mul]⟩
  have hrest : M * P.rest = 0 := by
    change M * (1 - Mᵀ * (Mᵀ)ᵀ) = 0
    rw [transpose_transpose, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hM,
      Matrix.one_mul, sub_self]
  let mix := fuse Mᵀ P.rest
  have hm : MeasurePreserving mix ((Grid.noise I).prod (Heat.noise W)) (Heat.noise W) :=
    fuse_preserving Mᵀ P.rest P.law_map
  have hback (p : Noise I × (W → ℝ)) : M *ᵥ mix p = p.1 := by
    simp only [mix, fuse, mulVec_add, mulVec_mulVec, hM, one_mulVec, hrest, zero_mulVec, add_zero]
  let remote (v : Pattern 2 V) := R (fillRegion V (exterior 0) v)
  have hrem : Measurable remote := hR.comp (continuous_fill _ _).measurable
  have hread (σ : SpinConfiguration 2) : remote (read V σ) = R σ := by
    apply hr
    intro i hi
    simp [fillRegion, LayerBridge.Exterior.read, show i ∈ V from hi]
  let H := (Pattern 2 S × Noise I) × Pattern 2 V
  let F (p : H × (W → ℝ)) := f ((p.1.1.1,mix (p.1.1.2,p.2) + remote p.1.2),p.1.2)
  have hF : Measurable F := hf.comp ((measurable_fst.fst.fst.prodMk
    ((hm.measurable.comp (measurable_fst.fst.snd.prodMk measurable_snd)).add
      (hrem.comp measurable_fst.snd))).prodMk measurable_fst.snd)
  have hrec (p : H × (W → ℝ)) : g (z (F p)) = p.1.1 := by
    simp only [F,h,mulVec_add,hback,remote,ho,add_zero]
  have hs := process_le (Heat.noise W) measurable_fst hz hF hg hrec
    ((μ.toMeasure.prod (Grid.noise I)).map (capture S U V A))
  refine (excess_congr hz ?_).trans_le hs
  have hp := ((MeasurePreserving.id μ.toMeasure).prod hm).comp
    (measurePreserving_prodAssoc μ.toMeasure (Grid.noise I) (Heat.noise W))
  rw [← hp.map_eq, Measure.map_map (measurable_readout S U V hG hf) hp.measurable,
    prod_map_id _ _ (measurable_capture S U V hA),
    Measure.map_map (measurable_process hF) ((measurable_capture S U V hA).prodMap measurable_id)]
  refine congrArg (fun h => Measure.map h ((μ.toMeasure.prod (Grid.noise I)).prod (Heat.noise W))) ?_
  have he (σ : SpinConfiguration 2) (p : Noise I × (W → ℝ)) :
      Precision.report G (σ,mix p) =
        mix (output A (σ,p.1),p.2) + remote (read V σ) := by
    have hx : output A (σ,p.1) = Precision.signal A σ + p.1 := rfl
    simp only [Precision.report, Heat.read, ht, one_smul, hread, hx, mix, fuse, mulVec_add]
    abel
  funext p
  exact congrArg (fun y => (f ((read S p.1.1,y),read V p.1.1),read U p.1.1))
    (he p.1.1 (p.1.2,p.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end

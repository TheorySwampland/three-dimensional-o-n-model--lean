module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Boundary
import ONModel3D.StatisticalMechanics.Resampling

/-! A finite marginal containing every neighbour of a set
factors into the retained density and the local Gibbs kernel.
The factorization is pointwise, including on frozen patterns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open MeasureTheory Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Surface (InRegion inRegion_of_gibbs updates_iff)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open NonGaussian (betaChi)
local notation "Ω" => SpinConfiguration 2
local notation "Law" => ProbabilityMeasure (SpinConfiguration 2)

variable {ν π : Law} {A B D : Finset Site}

theorem kernel_local (h : neighborhood A ⊆ A ∪ B)
    {σ τ : Ω} (hs : ∀ x ∈ B, σ x = τ x) (η : Pattern 2 A) :
    conditionalDensity betaChi A σ η = conditionalDensity betaChi A τ η := by
  have he (ξ : Pattern 2 A) (x : Site) (hx : x ∈ neighborhood A) :
      fillRegion A σ ξ x = fillRegion A τ ξ x := by
    by_cases ha : x ∈ A
    · simp [fillRegion,ha]
    simp [fillRegion,ha,hs x ((mem_union.mp (h hx)).resolve_left ha)]
  have hw (ξ : Pattern 2 A) :
      weight betaChi A (fun x => (σ x).val) ξ = weight betaChi A (fun x => (τ x).val) ξ := by
    rw [weight_fill,weight_fill]
    refine congrArg Real.exp (congrArg (betaChi * ·) (sum_congr rfl fun e he' => ?_))
    obtain ⟨hl,hr⟩ := endpoints_mem he'
    unfold target at hr
    rw [he ξ _ hl,he ξ _ hr]
  simp only [conditionalDensity,hw]

def localKernel (A B : Finset Site) (x : Pattern 2 B × Pattern 2 A) :=
  conditionalDensity betaChi A (fillRegion B XY.aligned x.1) x.2

theorem continuous_localKernel (A B : Finset Site) : Continuous (localKernel A B) :=
  (continuous_conditionalDensity 2 A).comp
    ((continuous_const.prodMk ((continuous_fill B XY.aligned).comp continuous_fst)).prodMk
      continuous_snd)

theorem kernel_read (h : neighborhood A ⊆ A ∪ B) (σ : Ω) (η : Pattern 2 A) :
    localKernel A B (read B σ,η) = conditionalDensity betaChi A σ η :=
  kernel_local h (fun x hx => by simp [fillRegion,LayerBridge.Exterior.read,hx]) η

private theorem local_tests (hν : InRegion betaChi D ν) (ha : A ⊆ D) (hb : B ⊆ D)
    (hd : Disjoint B A) (hn : neighborhood A ⊆ A ∪ B)
    (F : C(Pattern 2 B × Pattern 2 A,ℝ)) :
    (∫ σ, F (read B σ,read A σ) ∂ν.toMeasure) =
      ∫ x, F x * (localKernel A B x * windowDensity 2 B (betaChi,ν) x.1)
        ∂(reference 2 B).prod (reference 2 A) := by
  let G : C(Ω,ℝ) := F.comp ⟨fun σ => (read B σ, read A σ),
    (continuous_read B).prodMk (continuous_read A)⟩
  let H (x : Pattern 2 B × Pattern 2 A) := F x * localKernel A B x
  have hc : Continuous H := F.continuous.mul (continuous_localKernel A B)
  let K (b : Pattern 2 B) := ∫ a, H (b,a) ∂reference 2 A
  have hk : Continuous K := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := reference 2 A) (f := fun b a => H (b,a)) hc isCompact_univ
  have he (σ : Ω) (a : Pattern 2 A) :
      G (fillRegion A σ a) = F (read B σ,a) := by
    refine congrArg F (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · simp [LayerBridge.Exterior.read,fillRegion,disjoint_left.mp hd i.property]
    simp [LayerBridge.Exterior.read,fillRegion]
  have hg (σ : Ω) : resample betaChi A G σ = K (read B σ) := by
    simp only [K,H,kernel_read hn,resample,finiteExpectation,he,conditionalDensity,
      ← mul_div_assoc,integral_div]
  have hi : Integrable
      (fun x => F x * (localKernel A B x * windowDensity 2 B (betaChi,ν) x.1))
      ((reference 2 B).prod (reference 2 A)) :=
    (F.continuous.mul ((continuous_localKernel A B).mul
      ((windowDensity 2 B (betaChi,ν)).continuous.comp continuous_fst))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  refine (updates_iff.mp (hν A ha) G).trans ?_
  simp_rw [hg]
  refine (integral_window (hν B hb).window hk.measurable).trans ?_
  rw [integral_prod _ hi]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [K,H,← mul_assoc,integral_mul_const]

theorem density_step (hν : InRegion betaChi D ν) (ha : A ⊆ D) (hb : B ⊆ D)
    (hd : Disjoint B A) (hn : neighborhood A ⊆ A ∪ B) (σ : Ω) :
    windowDensity 2 (B ∪ A) (betaChi,ν) (read (B ∪ A) σ) =
      conditionalDensity betaChi A σ (read A σ) * windowDensity 2 B (betaChi,ν) (read B σ) := by
  have : (reference 2 B).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ↥B => sphereLaw 2)
  have : (reference 2 A).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ↥A => sphereLaw 2)
  rw [← Empirical.join_read hd σ,← kernel_read hn]
  refine congrFun (LayerChain.eq_of_density_tests ((reference 2 B).prod (reference 2 A))
    (Empirical.pairDensity ν betaChi hd).continuous
    ((continuous_localKernel A B).mul ((windowDensity 2 B (betaChi,ν)).continuous.comp
      continuous_fst)) ?_) (read B σ,read A σ)
  intro F
  exact (Empirical.pair_integral ν hν hb ha hd F.continuous.measurable).symm.trans
    (local_tests hν ha hb hd hn F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end

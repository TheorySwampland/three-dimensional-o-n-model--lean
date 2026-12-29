module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Absorb.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical
import Mathlib.Tactic.FieldSimp

/-! Multiply the finite-rank terms by the observed marginal densities
to obtain a separated replacement of the full three-block density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open MeasureTheory Filter Finset StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open NonGaussian (betaChi)

local notation "Cfg" => SpinConfiguration 2
local notation "free" => Recovery.Block.Compact.Cut.law

private theorem pair_depends {A B : Finset Site} {f : Pattern 2 A × Pattern 2 B → ℝ} :
    DependsOn (fun σ => f (read A σ,read B σ)) (↑(A ∪ B) : Set Site) := by
  intro σ τ h
  apply congrArg f
  exact Prod.ext (funext fun x => h x.val (mem_union_left _ x.property))
    (funext fun x => h x.val (mem_union_right _ x.property))

private theorem density_ratio_bounded (π : ProbabilityMeasure Cfg) (A B : Finset Site) :
    Bounded (fun σ => density π A σ / density π B σ) := by
  let f : C(Cfg,ℝ) := ⟨_, (density_cont π A).div (density_cont π B)
    (fun σ => (density_pos π B σ).ne')⟩
  exact ⟨f.continuous.measurable,‖f‖,fun σ =>
    (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm σ)⟩

/-- Each annulus has an approximation by a fixed number of products
of bounded tests on the inner and outer endpoint records. -/
theorem replacements {ν : ProbabilityMeasure Cfg} (hν : IsFreeBoundaryState betaChi ν)
    {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, ∀ᶠ t : ℕ in atTop, ∀ o : Site,
      let π := free (collar o t)
      let J := planeRecord o t
      let U := wall o (8*t)
      let W := wall o (24*t)
      ∃ a b : Fin k → Cfg → ℝ,
        (∀ i, Bounded (a i)) ∧ (∀ i, Bounded (b i)) ∧
        (∀ i, DependsOn (a i) (↑(J ∪ U) : Set Site)) ∧
        (∀ i, DependsOn (b i) (↑(J ∪ W) : Set Site)) ∧
        (∫ σ, |1 - (∑ i, a i σ * b i σ / density π (J ∪ W ∪ U) σ)| ∂π.toMeasure) ≤ η := by
  obtain ⟨C,_,h⟩ := Empirical.collar_rank hν hη
  refine ⟨Empirical.count C η,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with t hR ht o
  dsimp only
  obtain ⟨f,g,hf,hg,hfb,hgb,herr⟩ := hR o ht
  let π := free (collar o t)
  let J := planeRecord o t
  let U := wall o (8*t)
  let W := wall o (24*t)
  let F (i) (σ : Cfg) := f i (read J σ,read U σ)
  let G (i) (σ : Cfg) := g i (read J σ,read W σ)
  let a (i) (σ : Cfg) := F i σ * density π (J ∪ U) σ
  let b (i) (σ : Cfg) := G i σ * (density π (J ∪ W) σ / density π J σ)
  have hF (i) : Bounded (F i) := by
    have hf' : Bounded (f i) := ⟨hf i,Empirical.threshold C η,
      fun x => by rw [abs_of_nonneg (hfb i x).1]; exact (hfb i x).2⟩
    exact hf'.comp ((continuous_read J).prodMk (continuous_read U)).measurable
  have hG (i) : Bounded (G i) := by
    have hg' : Bounded (g i) := ⟨hg i,Empirical.threshold C η,
      fun x => by rw [abs_of_nonneg (hgb i x).1]; exact (hgb i x).2⟩
    exact hg'.comp ((continuous_read J).prodMk (continuous_read W)).measurable
  have hFd (i) : DependsOn (F i) (↑(J ∪ U) : Set Site) := pair_depends
  have hGd (i) : DependsOn (G i) (↑(J ∪ W) : Set Site) := pair_depends
  have hJd : DependsOn (density π J) (↑(J ∪ W) : Set Site) :=
    (density_depends π J).mono (coe_subset.mpr subset_union_left)
  refine ⟨a,b,fun i => (hF i).mul (density_bounded π (J ∪ U)),
    fun i => (hG i).mul (density_ratio_bounded π (J ∪ W) J),?_,?_,?_⟩
  · intro i σ τ he
    change F i σ * density π (J ∪ U) σ = F i τ * density π (J ∪ U) τ
    rw [hFd i he,density_depends π (J ∪ U) he]
  · intro i σ τ he
    change G i σ * (density π (J ∪ W) σ / density π J σ) =
      G i τ * (density π (J ∪ W) τ / density π J τ)
    rw [hGd i he,density_depends π (J ∪ W) he,hJd he]
  have hratio (σ : Cfg) : Empirical.annularRatio o ht (read J σ,read U σ,read W σ) =
      density π (J ∪ W ∪ U) σ * density π J σ /
        (density π (J ∪ U) σ * density π (J ∪ W) σ) :=
    cornerRatio_read π (Empirical.report_inner o t) (Empirical.report_outer o t)
      (Empirical.endpoints_disjoint o ht) σ
  have hterm (σ : Cfg) (i) :
      a i σ * b i σ / density π (J ∪ W ∪ U) σ =
      F i σ * G i σ / Empirical.annularRatio o ht (read J σ,read U σ,read W σ) := by
    rw [hratio]
    dsimp only [a,b]
    field_simp [(density_pos π J σ).ne',(density_pos π (J ∪ U) σ).ne',
      (density_pos π (J ∪ W) σ).ne',(density_pos π (J ∪ W ∪ U) σ).ne']
  change (∫ σ, |1 - (∑ i, a i σ * b i σ / density π (J ∪ W ∪ U) σ)| ∂π.toMeasure) ≤ η
  simp_rw [hterm,← sum_div]
  exact herr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end

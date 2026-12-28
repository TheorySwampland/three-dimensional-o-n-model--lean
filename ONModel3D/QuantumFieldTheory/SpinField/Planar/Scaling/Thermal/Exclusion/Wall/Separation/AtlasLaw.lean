module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Whole

/-! Passing a finite report through the compact record preserves
its total mass on every magnetic event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {X Y : ι → Reading} {U : Ultrafilter ι}
  {α : Type} [Fintype α] {Z : α → ι → Reading} {M : α → FiniteMeasure Atlas}

def chartLaw (Q : FieldLaw 2) : ProbabilityMeasure Atlas := Q.map chart

def Collected (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (X : ι → Reading) (M : FiniteMeasure Atlas) : Prop :=
  ∀ G : Atlas →ᵇ ℝ, Tendsto
    (fun i => ∫ σ, X i σ * G (chart (Window.normalized h (j i) σ)) ∂vacuum)
    l (𝓝 (∫ x, G x ∂M.toMeasure))

theorem Collected.total [l.NeBot] (hm : ∀ a, Collected h l j (Z a) (M a))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hx : ∀ a i, Valid (Z a i)) (hz : ∀ i σ, ∑ a, Z a i σ = 1) :
    ∑ a, (M a).toMeasure = (chartLaw Q).toMeasure := by
  have he : ∑ a, M a = (chartLaw Q).toFiniteMeasure := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro G
    let F := G.compContinuous ⟨_,chart_continuous⟩
    rw [FiniteMeasure.toMeasure_sum,integral_finsetSum_measure (fun _ _ => G.integrable _)]
    change _ = ∫ x, G x ∂Q.toMeasure.map chart
    rw [integral_map chart_continuous.measurable.aemeasurable
      G.continuous.aestronglyMeasurable]
    refine tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun a _ => hm a G))
      ((whole_limit h hν hS hj F).congr fun i => ?_)
    let T := fun σ => G (chart (Window.normalized h (j i) σ))
    have hi : Integrable T vacuum := by
      have hc := (lattice_scaled hS (probeUnit ν S p)).continuous (Window.mesh h (j i))
      exact (G.continuous.comp (chart_continuous.comp hc)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have ha (a) (_ : a ∈ Finset.univ) : Integrable (fun σ => Z a i σ * T σ) vacuum := by
      simp_rw [mul_comm (Z a i _)]
      exact hi.mul_bdd (hx a i).1.aestronglyMeasurable
        (c := 1) (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact (hx a i).abs σ)
    change (∫ σ, T σ ∂vacuum) = ∑ a, ∫ σ, Z a i σ * T σ ∂vacuum
    rw [← integral_finsetSum _ ha]
    exact integral_congr_ae (.of_forall fun σ => by simp only [← Finset.sum_mul,hz,one_mul])
  exact FiniteMeasure.toMeasure_sum.symm.trans (congrArg FiniteMeasure.toMeasure he)

theorem collect (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j (U : Filter ι) atTop)
    (hx : ∀ a i, Valid (Z a i)) (hz : ∀ i σ, ∑ a, Z a i σ = 1) :
    ∃ M : α → FiniteMeasure Atlas, (∑ a, (M a).toMeasure) = (chartLaw Q).toMeasure ∧
      ∀ a, Collected h (U : Filter ι) j (Z a) (M a) := by
  choose M hm using fun a => measured_limit h hS U j (hx a)
  exact ⟨M,Collected.total hm hν hS hj hx hz,hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

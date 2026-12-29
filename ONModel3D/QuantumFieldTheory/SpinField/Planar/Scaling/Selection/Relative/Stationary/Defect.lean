module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Stationary.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Family

/-! The anchor and all detector coordinates of the actual
stationary family follow from the generator criterion and the
recognition of the finitely many detector words on stationary arcs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary

open Filter Module Terminal Residue Residue.Fixed
open Reference (Detector Table)
open scoped Topology

variable {A ι κ X : Type} [Fintype A] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : X → Table A} {P : Pattern A → MvPowerSeries ι ℝ}
    {b : Basis ι ℝ X} {D : Detector A X} {F : ι → MvPowerSeries ι ℂ}
    {g : κ → (ι → ℝ) → ℝ}

private theorem constant {f : ℝ → X} {u : ℕ → X} (h : Expands f u) (hu : ∀ n, n ≠ 0 → u n = 0) :
    ∀ᶠ t in 𝓝 0, f t = f 0 := by
  have hc : ∀ᶠ t in 𝓝 0, f t = u 0 := by
    filter_upwards [h] with t ht
    have hh : HasSum (fun n => t^n • u n) (t^0 • u 0) :=
      hasSum_single 0 fun n hn => by rw [hu n hn,smul_zero]
    simpa only [pow_zero,one_smul] using ht.unique hh
  exact hc.mono fun _ he => he.trans hc.self_of_nhds.symm

theorem Traces.defect (h : Traces b D F P p) (t : ι → ℝ)
    (hx : ∀ i, column b D _ P i = MvPowerSeries.C (t i) + MvPowerSeries.X i)
    (hi : Generates F g) (hg : ∀ i, AnalyticAt ℝ (g i) 0) :
    Reference.Vanishes (fun z : X => fun i => g i (b.equivFunL z))
      (fun _ : Unit => D.defect p) := by
  intro c hc h₀ hz _
  obtain ⟨v,hv⟩ := hc
  obtain ⟨a,ha,hr⟩ := exists_arc (chart_zero b hv h₀)
  choose u hu he using h c v hv h₀ a ha hr ((hi.arc hg hv h₀ ha hr).mpr hz)
  have hh := (evaluate hu).sub (Restriction.expands_coeff hv)
  have hs := constant hh fun k hk => sub_eq_zero.mpr (positive hr hx he k hk)
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [hs] with r h'
  have hread : D.eval (p (c r)) = D.eval (p 0) + c r := by
    simp only [h₀,sub_zero] at h'
    exact sub_eq_iff_eq_add.mp h'
  simp [Detector.defect,hread,FormalMultilinearSeries.coeff]

variable [FiniteDimensional ℝ X] [Nonempty A] [MeasurableSpace A] [TopologicalSpace A]
    [DiscreteTopology A] [BorelSpace A] {m : ℕ} {K : Reference.Channel m A}
    {U : X → Reference.Reader A} {G : X → Reference.Source}

theorem Traces.family (h : Traces b D F P p) (t : ι → ℝ)
    (hx : ∀ i, column b D _ P i = MvPowerSeries.C (t i) + MvPowerSeries.X i)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hi : Generates F g) (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hd : ∀ y, AnalyticAt ℝ (fun z => p z D.sites y) 0)
    (hp : Prepare.Tests (fun z : X => fun i => g i (b.equivFunL z))
      (fun z => Reference.Admits K (U z) (G z) (p z))) :
    Nonempty (Reference.Family K D (fun z : X => fun i => g i (b.equivFunL z)) U G p) := by
  refine Prepare.family (fun i => (hg i).comp_of_eq
    (b.equivFunL.toContinuousLinearMap.analyticAt _) (map_zero _)) ?_ hp hd (h.defect t hx hi hg)
  funext i
  rw [map_zero]
  exact hi.zero hz i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary

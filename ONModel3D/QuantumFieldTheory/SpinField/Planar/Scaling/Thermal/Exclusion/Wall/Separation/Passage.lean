module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Topology.Ultrafilter
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! Transport of small angular observations by moving a positive pair
inside the unread open region. Tests may vary with the spacing and
the point width. Their limiting expectation, not their microscopic
realization, is continued analytically. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Dominates

open Filter MeasureTheory
open scoped Topology

variable {ι : Type*} {l : Filter ι} {D : ι → Set Site}
  {μ ν : ι → Measure Spin} {N : ι → ℕ}

private def cost (μ ν : Measure Spin) (ε : ℝ) (X : Reading) :=
  (∫ σ, X σ ∂μ) + max 0 (ε - ∫ σ, X σ ∂ν)

private theorem approximate (μ ν : Measure Spin) (D : Set Site) (ε : ℝ)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ X : Reading, Valid X ∧ DependsOn X D ∧
      ∀ Y : Reading, Valid Y → DependsOn Y D → cost μ ν ε X < cost μ ν ε Y + δ := by
  let A := {r | ∃ X : Reading, Valid X ∧ DependsOn X D ∧ cost μ ν ε X = r}
  have hn : A.Nonempty :=
    ⟨_,fun _ => 0,⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩,fun _ _ _ => rfl,rfl⟩
  have hb : BddBelow A := by
    refine ⟨0,?_⟩
    rintro _ ⟨X,hX,_,rfl⟩
    exact add_nonneg (integral_nonneg fun σ => (hX.2 σ).1) (le_max_left ..)
  obtain ⟨_,⟨X,hX,hD,rfl⟩,he⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right _ hd)
  exact ⟨X,hX,hD,fun Y hY hD' => he.trans_le
    (add_le_add_left (csInf_le hb ⟨Y,hY,hD',rfl⟩) _)⟩

/-- Testing a single moving observable along each ultrafilter suffices
for the full uniform small-set estimate. -/
theorem of_limits (hn : Tendsto N l atTop)
    (h : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → ∀ X : ι → Reading,
      (∀ i, Valid (X i)) → (∀ i, DependsOn (X i) (D i)) →
      Tendsto (fun i => ∫ σ, X i σ ∂μ i) (U : Filter ι) (𝓝 0) →
      Tendsto (fun i => ∫ σ, X i σ ∂ν i) (U : Filter ι) (𝓝 0)) :
    Dominates l D μ ν := by
  classical
  intro ε hε
  by_contra hbad
  let r := fun i => (1:ℝ) / (N i + 1)
  have hr : Tendsto r l (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hn
  choose X hx hd ha using fun i =>
    approximate (μ i) (ν i) (D i) ε (by unfold r; positivity : 0 < r i)
  let f := fun i => cost (μ i) (ν i) ε (X i)
  have hp (i) : 0 ≤ ∫ σ, X i σ ∂μ i := integral_nonneg fun σ => ((hx i).2 σ).1
  have hf (i) : 0 ≤ f i := add_nonneg (hp i) (le_max_left ..)
  have hc : MapClusterPt 0 l f := by
    apply mapClusterPt_iff_frequently.mpr
    intro A hA
    obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp hA
    by_contra hh
    apply hbad
    refine ⟨δ/2,half_pos hδ,?_⟩
    filter_upwards [not_frequently.mp hh,hr.eventually_lt_const (half_pos hδ)]
      with i hi hi' Y hv hz hy
    by_contra hne
    apply hi
    apply hu
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (hf i)]
    have hk : cost (μ i) (ν i) ε Y < δ/2 := by
      rw [cost,max_eq_left (sub_nonpos.mpr (le_of_not_gt hne)),add_zero]
      exact hy
    exact (ha i Y hv hz).trans ((add_lt_add hk hi').trans_eq (add_halves δ))
  obtain ⟨U,hU,ht⟩ := mapClusterPt_iff_ultrafilter.mp hc
  have h₁ : Tendsto (fun i => ∫ σ, X i σ ∂μ i) (U : Filter ι) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hp
      (fun _ => le_add_of_nonneg_right (le_max_left ..))
  have h₂ := (ht.add (h U hU X hx hd h₁))
  rw [add_zero] at h₂
  exact hε.not_ge (ge_of_tendsto h₂ (.of_forall fun i => by
    have hu := le_max_right (0:ℝ) (ε - ∫ σ, X i σ ∂ν i)
    unfold f cost
    linarith only [hu,hp i]))

theorem mono_filter {m : Filter ι} (h : Dominates l D μ ν) (hm : m ≤ l) :
    Dominates m D μ ν := by
  intro ε hε
  obtain ⟨δ,hδ,h₁⟩ := h ε hε
  exact ⟨δ,hδ,h₁.filter_mono hm⟩

theorem trans {ρ : ι → Measure Spin} (h : Dominates l D μ ν)
    (h' : Dominates l D ν ρ) : Dominates l D μ ρ := by
  intro ε hε
  obtain ⟨δ,hδ,h₁⟩ := h' ε hε
  obtain ⟨γ,hγ,h₂⟩ := h δ hδ
  refine ⟨γ,hγ,?_⟩
  filter_upwards [h₁,h₂] with i h₃ h₄ X hx hd hu
  exact h₃ X hx hd (h₄ X hx hd hu)

theorem of_square {C : ℝ} (hc : 0 < C)
    (h : ∀ᶠ i in l, ∀ X : Reading, Valid X → DependsOn X (D i) →
      (∫ σ, X σ ∂ν i) ^ 2 ≤ C * ∫ σ, X σ ∂μ i) :
    Dominates l D μ ν := by
  intro ε hε
  refine ⟨ε^2/C,by positivity,?_⟩
  filter_upwards [h] with i hi X hx hd hu
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((hi X hx hd).trans_lt ((lt_div_iff₀' hc).mp hu))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → ι → Measure Spin}
  {K : Set E} {x₀ x : E}

/-- A small-set estimate on one open patch extends along a connected
set of point positions. The estimate is not required to be locally
uniform in the position at the starting end. -/
theorem along (hn : Tendsto N l atTop) (hk : IsPreconnected K)
    (h₀ : K ∈ 𝓝 x₀) (hx : x ∈ K)
    (he : ∀ᶠ y in 𝓝 x₀, Dominates l D μ (V y))
    (ha : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → ∀ X : ι → Reading,
      (∀ i, Valid (X i)) → (∀ i, DependsOn (X i) (D i)) →
      ∃ f : E → ℝ, AnalyticOnNhd ℝ f K ∧ ∀ y ∈ K,
        Tendsto (fun i => ∫ σ, X i σ ∂V y i) (U : Filter ι) (𝓝 (f y))) :
    Dominates l D μ (V x) := by
  refine of_limits hn ?_
  intro U hU X hX hd hz
  obtain ⟨f,hf,hv⟩ := ha U hU X hX hd
  have h : f =ᶠ[𝓝 x₀] fun _ => 0 := by
    filter_upwards [he,h₀] with y hy hy'
    exact tendsto_nhds_unique (hv y hy') ((hy.mono_filter hU).transfer hX hd hz)
  have h' : f x = 0 := hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    hk (mem_of_mem_nhds h₀) h hx
  exact h' ▸ hv x hx

open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2)
open scoped ENNReal

private theorem mirror (p : Pair) {A D : Set Site} (n : Normal) (k : ℤ)
    (ha : A.Finite) (hd : D.Finite) (hl : A ⊆ {x | n.ht x ≤ k})
    (hr : D ⊆ {x | k ≤ n.ht x}) (hs : DependsOn p.source A)
    {C : ℝ} (hc : 0 < C)
    (he : (∫ σ, p.source σ * p.source (σ ∘ n.mirror k) ∂vacuum) ≤ C)
    {X : Reading} (hx : Valid X) (hp : DependsOn X D) :
    (∫ σ, X σ ∂(fieldMeasure p).toMeasure)^2 ≤ C * ∫ σ, X σ ∂vacuum := by
  have hu := (NonGaussian.Threshold.reflected NonGaussian.Threshold.free_at_chi).1
  have hv : IsLocalL2 vacuum A p.source :=
    ⟨p.source_measurable,(p.X * p.Y).continuous.memLp_of_hasCompactSupport
      (.of_compactSpace _),hs⟩
  have hw : IsLocalL2 vacuum D X :=
    ⟨hx.1,.of_bound hx.1.aestronglyMeasurable 1
      (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hx.abs _),hp⟩
  have hm : Measurable fun σ : Spin => σ ∘ n.mirror k :=
    Measurable.of_eval fun x => measurable_pi_apply (n.mirror k x)
  have hY : Valid (fun σ => X σ * X (σ ∘ n.mirror k)) := by
    refine ⟨hx.1.mul (hx.1.comp hm),fun σ => ?_⟩
    exact ⟨mul_nonneg (hx.2 _).1 (hx.2 _).1,
      (mul_le_of_le_one_right (hx.2 _).1 (hx.2 _).2).trans (hx.2 _).2⟩
  have hi := integral_mono (hY.int vacuum) (hx.int vacuum)
    (fun _ => mul_le_of_le_one_right (hx.2 _).1 (hx.2 _).2)
  have hz : (∫ σ, X σ ∂(fieldMeasure p).toMeasure) =
      ∫ σ, p.source σ * X σ ∂vacuum := by
    change (∫ σ, X σ ∂vacuum.withDensity (fun σ => ENNReal.ofReal (p.source σ))) = _
    rw [integral_withDensity_eq_integral_toReal_smul p.source_measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [ENNReal.toReal_ofReal (p.source_nonneg σ),smul_eq_mul]
  rw [hz]
  exact (NonGaussian.Dipole.Reflection.scalar_sq_le hu n (le_refl k) ha hl hd hr hv hw).trans
    (mul_le_mul he hi (integral_nonneg fun σ => (hY.2 σ).1) hc.le)

/-- A single lattice mirror can supply the estimate at one end of
the path, even for observables with no continuity in the spins. -/
theorem of_mirror {P : ι → Pair} {C : ℝ} (hc : 0 < C)
    (h : ∀ᶠ i in l, ∃ (A : Set Site) (n : Normal) (k : ℤ),
      A.Finite ∧ (D i).Finite ∧ A ⊆ {x | n.ht x ≤ k} ∧ D i ⊆ {x | k ≤ n.ht x} ∧
      DependsOn (P i).source A ∧
      (∫ σ, (P i).source σ * (P i).source (σ ∘ n.mirror k) ∂vacuum) ≤ C) :
    Dominates l D (fun _ => vacuum) (fun i => (fieldMeasure (P i)).toMeasure) := by
  apply of_square hc
  filter_upwards [h] with i hi X hx hd
  obtain ⟨_,n,k,ha,hD,hl,hr,hs,he⟩ := hi
  exact mirror (P i) n k ha hD hl hr hs hc he hx hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Dominates

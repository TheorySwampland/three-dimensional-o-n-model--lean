module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Selection

/-! # Approximating a fixed radial point vector by one lattice monomial -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open Insertion.Radial
open scoped Topology InnerProductSpace Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ A C ε δ ρ t : ℝ}
    {F G : Point 2 → Point 2} {φ ψ : Point 2 → ℝ}
    {n : ℕ → ℕ} {m k r d : ℕ}

variable {p : Target} {D : Fin p.size → Finset Site}

abbrev near (K : Kernel 2) (Δ : ℝ) (z : Spacing → Spacing) (δ : ℝ) :=
  row (r := r) K Δ (Transport.inner 64) (Transport.innerWeight Δ 64) z δ

abbrev input (K : Kernel 2) (Δ : ℝ) (z : Spacing → Spacing) (δ : ℝ) :=
  table (r := r) K Δ (Transport.inner 64) (Transport.innerWeight Δ 64) z δ

theorem apart (p : Target) : ∃ b : ℝ, 0 < b ∧ ∀ i j, i ≠ j →
    3 * b ≤ dist (p.position i) (p.position j) := by
  have hh : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j →
      3 * b ≤ dist (p.position i) (p.position j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact .of_forall fun _ h => (h he).elim
    have hd := dist_pos.mpr (p.domain.1.ne he)
    have h₁ : ∀ᶠ b : ℝ in 𝓝[>] 0, b ≤ dist (p.position i) (p.position j) / 3 :=
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by positivity))
    exact h₁.mono fun b hb _ => by linarith
  exact ((show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin).and hh).exists

theorem point_close (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (p : Target) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ y : Config 2 p.size, dist y p.position ≤ b →
      ‖point K Δ (Transport.inner 64) (Transport.innerWeight Δ 64) p.color y -
        mark K Δ p‖ ≤ ε ∧ ∀ i j, i ≠ j → b ≤ dist (y i) (y j) := by
  have hp := (inner_model (magnetic_conformal hc)).good p.domain
  have hcont : Continuous fun y : Config 2 p.size => Transport.inner 64 ∘ y :=
    by unfold Transport.inner; fun_prop
  have hf : ContinuousAt (point K Δ (Transport.inner 64) (Transport.innerWeight Δ 64)
      p.color) p.position :=
    ((state_smooth hc p.color hp).continuousAt.comp hcont.continuousAt).const_smul
      (∏ _ : Fin p.size, ((64:ℝ)⁻¹)^Δ)
  obtain ⟨u,hu,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Metric.tendsto_nhds.mp
    hf.tendsto ε he)
  obtain ⟨v,hv,ha⟩ := apart p
  refine ⟨min u v, lt_min hu hv, fun y hy => ⟨?_, ?_⟩⟩
  · rw [← dist_eq_norm]
    exact (hb (Metric.mem_closedBall.mpr (hy.trans (min_le_left ..)))).le
  intro i j hij
  have hi := dist_le_pi_dist y p.position i
  have hj := dist_le_pi_dist y p.position j
  have h₁ := dist_triangle (p.position i) (y i) (p.position j)
  have h₂ := dist_triangle (y i) (y j) (p.position j)
  rw [dist_comm (p.position i) (y i)] at h₁
  linarith only [h₁,h₂,ha i j hij,hi,hj,hy,min_le_right u v]

theorem product_close (hs : ∀ i, D i ⊆ shell r)
    (he : ∀ i, ∀ y ∈ D i, dist (position (mesh r) y) (p.position i) ≤ ε)
    (hε : 0 < ε) {x : Fin p.size → ↥(shell r)}
    (hx : coefficient z (product z p r D hs) x ≠ 0) :
    dist (locate r x) p.position ≤ ε := by
  refine (dist_pi_le_iff hε.le).mpr fun i => he i _ ?_
  by_contra hn
  apply hx
  have hz : window z r (D i) (x i).val = 0 := ite_eq_right hn
  change (∏ i, window z r (D i) (x i).val) / (z (mesh r)).val^p.size = 0
  rw [Finset.prod_eq_zero (f := fun a => window z r (D a) (x a).val)
    (Finset.mem_univ i) hz, zero_div]

theorem average_close {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] (s : Finset I) (a : I → ℝ) (Y : I → E) (y : E)
    (ha : ∀ i, 0 ≤ a i) (hm : ∑ i, a i = 1)
    (hc : ∀ i, a i ≠ 0 → i ∈ s ∧ ‖Y i - y‖ ≤ ε) :
    ‖(∑ i ∈ s, a i • Y i) - y‖ ≤ ε := by
  have hs : ∑ i ∈ s, a i = 1 := by
    refine Eq.trans ?_ hm
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      Classical.byContradiction fun hn => hi (hc i hn).1
  have hy : (∑ i ∈ s, a i • Y i) - y = ∑ i ∈ s, a i • (Y i - y) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul]
  rw [hy]
  refine (norm_sum_le _ _).trans ?_
  have hh (i : I) : ‖a i • (Y i - y)‖ ≤ a i * ε := by
    by_cases hn : a i = 0
    · simp [hn]
    rw [norm_smul, Real.norm_of_nonneg (ha i)]
    exact mul_le_mul_of_nonneg_left (hc i hn).2 (ha i)
  refine (Finset.sum_le_sum fun i _ => hh i).trans_eq ?_
  rw [← Finset.sum_mul, hs, one_mul]

theorem realize (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (p : Target) (he : 0 < ε) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ᶠ r : ℕ in atTop,
      ∃ P : Monomial r, P.Bound ν p.size C ∧ P.OddBoth ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ b → ‖near K Δ z δ P - mark K Δ p‖ ≤ ε := by
  obtain ⟨b,hb,hclose⟩ := point_close (magneticExtension_conformal hν hS h) p he
  obtain ⟨C,hC,hh⟩ := Transport.average_uniform hν hS h hb
  refine ⟨C,b,hC,hb,?_⟩
  filter_upwards [hh, eventually_gt_atTop 0] with r hr hpos
  choose D hs hd hc he' using fun i => hr _ (p.domain.2 i)
  refine ⟨product z p r D hs, product_bound hs hc, product_odd p D hs, ?_⟩
  intro δ _ hδ
  refine average_close (Finset.univ.filter (Spaced δ))
    (coefficient z (product z p r D hs))
    (fun x => point K Δ (Transport.inner 64) (Transport.innerWeight Δ 64)
      p.color (locate r x)) _ (product_nonneg z hs) (product_mass z hs hd) ?_
  intro x hx
  have h₁ := hclose _ (product_close hs he' hb hx)
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, h₁.1⟩
  intro i j hij
  have h₂ := hδ.trans (h₁.2 i j hij)
  change δ ≤ dist (position (mesh r) (x i).val) (position (mesh r) (x j).val) at h₂
  rwa [Transport.site_distance, mesh_val hpos, ← div_eq_inv_mul,
    le_div_iff₀ (Nat.cast_pos.mpr hpos)] at h₂

section

variable [FiniteDimensional ℝ (low K Δ)]

def project (K : Kernel 2) (Δ : ℝ) [FiniteDimensional ℝ (low K Δ)] :
    Hilbert K Δ →L[ℝ] low K Δ :=
  (low K Δ).orthogonalProjectionOnto

def basisMap (K : Kernel 2) (Δ : ℝ) [FiniteDimensional ℝ (low K Δ)] (p : Target) :=
  project K Δ (mark K Δ p)

def span (K : Kernel 2) (Δ : ℝ) [FiniteDimensional ℝ (low K Δ)] : Submodule ℝ (low K Δ) :=
  Submodule.span ℝ (Set.range (basisMap K Δ))

theorem near_span {P : Monomial r} (hr : 0 < r) (hd : 0 < δ) (ho : P.OddBoth) :
    project K Δ (near K Δ z δ P) ∈ span K Δ := by
  unfold near row
  rw [map_sum]
  refine Submodule.sum_mem _ fun x hx => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨P.degree, P.color, ho, locate r x,
    domain_locate hr hd (Finset.mem_filter.mp hx).2⟩, rfl⟩

theorem input_span {P : Poly r} (hr : 0 < r) (hd : 0 < δ) (ho : P.OddBoth) :
    project K Δ (input K Δ z δ P) ∈ span K Δ := by
  unfold input table
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  by_cases hi : P.coeff i = 0
  · rw [hi, zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (near_span hr hd (ho i hi))

theorem project_norm (x : Hilbert K Δ) : ‖project K Δ x‖ ≤ ‖x‖ :=
  (low K Δ).norm_orthogonalProjectionOnto_apply_le x

theorem correction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {B : ℝ} (hB : 0 < B) :
    ∃ (d : ℕ) (C b : ℝ), 0 < C ∧ 0 < b ∧ ∀ᶠ r : ℕ in atTop,
      ∀ δ : ℝ, 0 < δ → δ ≤ b →
      ∀ v : Hilbert K Δ, ‖v‖ ≤ B → project K Δ v ∈ span K Δ →
        ∃ Q : Poly r, Q.Bound ν d C ∧ Q.OddBoth ∧
          project K Δ (input K Δ z δ Q) = project K Δ v := by
  obtain ⟨m,p,A,ε,hA,he,hcorr⟩ := selection (basisMap K Δ)
  choose D b hD hb hv using fun i => realize hν hS h (p i) he
  obtain ⟨ρ,hρ,hb'⟩ := (show ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, ρ ≤ b i from by
    have ht : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ i, ρ ≤ b i :=
      eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (hb i))
    exact ((show ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ from self_mem_nhdsWithin).and ht).exists)
  let D' := A*B + ∑ i, D i
  let d := m + ∑ i, (p i).size
  have hD₁ : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => (hD i).le
  have hD' : A*B ≤ D' := le_add_of_nonneg_right hD₁
  refine ⟨d,D',ρ,(mul_pos hA hB).trans_le hD',hρ,?_⟩
  filter_upwards [eventually_all.mpr hv, eventually_gt_atTop 0]
    with r hr hr' δ hδ hd v hnorm hv'
  choose P hP ho hc using hr
  let Y := fun i => project K Δ (near K Δ z δ (P i))
  have hh (i) : ‖Y i - basisMap K Δ (p i)‖ ≤ ε := by
    unfold Y basisMap
    rw [← map_sub]
    exact (project_norm _).trans (hc i δ hδ (hd.trans (hb' i)))
  obtain ⟨c, hcost, heq⟩ := hcorr Y (fun i => near_span hr' hδ (ho i)) hh _ hv'
  refine ⟨⟨m,c,P⟩, ⟨Nat.le_add_right .., ?_, ?_⟩, fun i _ => ho i, ?_⟩
  · intro i
    exact (hcost i).trans ((mul_le_mul_of_nonneg_left
      ((project_norm v).trans hnorm) hA.le).trans hD')
  · intro i
    have hdi : (p i).size ≤ d := le_add_of_le_right
      (Finset.single_le_sum (f := fun j => (p j).size) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))
    have hi : D i ≤ D' := le_add_of_nonneg_of_le (mul_pos hA hB).le
      (Finset.single_le_sum (f := D) (fun j _ => (hD j).le) (Finset.mem_univ i))
    exact ⟨(hP i).degree.trans hdi, fun j x => ((hP i).weight j x).trans
      (div_le_div_of_nonneg_right hi (Report.unit_pos hν hr').le)⟩
  · simp only [input, table, map_sum, map_smul]
    exact heq

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Cut.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Limit.Density
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Bounded
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded measurable product over disjoint annuli can be tested
under the infinite free law through a fixed finite window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open MeasureTheory Filter Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open NonGaussian (betaChi)
open Stress.Fixed.Construction.ContactGrid (aligned_exterior)
open scoped Topology

local notation "Cfg" => SpinConfiguration 2
local notation "free" => Recovery.Block.Compact.Cut.law

variable {ν : ProbabilityMeasure Cfg}

private theorem tendsto_free_test (hν : IsFreeBoundaryState betaChi ν) {A : Finset Site}
    {F : Cfg → ℝ} (hF : Bounded F) (hd : DependsOn F (A : Set Site)) :
    Tendsto (fun V : Finset Site => ∫ σ, F σ ∂(free V).toMeasure) atTop
      (𝓝 (∫ σ, F σ ∂ν.toMeasure)) := by
  let q (x : Pattern 2 A) := F (fillRegion A PhaseDiagram.XY.aligned x)
  have hq : Bounded q := hF.comp (continuous_fill A _).measurable
  obtain ⟨C,hC⟩ := hq.bound
  have he (σ : Cfg) : q (fun i => σ i.val) = F σ :=
    hd (fun x hx => by
      have hx' : x ∈ A := hx
      rw [fillRegion,dite_eq_left hx'])
  have ht := tendsto_volume_window (Ω := id) (N := 2)
    tendsto_const_nhds (fun V => eventually_ge_atTop V) (Forecast.free_tendsto hν)
    hq.meas (fun x => by rw [Real.norm_eq_abs]; exact hC x)
  simp only [id_eq,he] at ht
  simpa only [Recovery.Block.Compact.Cut.law, ← aligned_exterior] using ht

/-- A sufficiently small absolute moment on every isolated collar pays
the same geometric factor per annulus in the infinite volume. -/
theorem free_product (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η : ℝ, 0 < η ∧ ∀ {t : ℕ}, 1 ≤ t → ∀ (o : Site) (n : ℕ) (b : ℕ → Cfg → ℝ),
      (∀ i ∈ range n, Bounded (b i)) →
      (∀ i ∈ range n, DependsOn (b i) (zone o (scale t i) : Set Site)) →
      (∀ i ∈ range n, (∫ σ, |b i σ| ∂(free (collar o (scale t i))).toMeasure) ≤ η) →
      (∫ σ, |∏ i ∈ range n, b i σ| ∂ν.toMeasure) ≤ (1/(32:ℝ)^4)^n := by
  obtain ⟨C,hC,hcut⟩ := measurable_product
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  let η : ℝ := (1/(32:ℝ)^4)/C
  refine ⟨η,by positivity,?_⟩
  intro t ht o n b hb hd hl
  let g (i : ℕ) (σ : Cfg) := if i ∈ range n then |b i σ| else 0
  let F (σ : Cfg) := ∏ i ∈ range n, g i σ
  let A := (range n).biUnion fun i => collar o (scale t i)
  have hg (i : ℕ) : Bounded (g i) := by
    by_cases hi : i ∈ range n
    · simpa only [g,ite_eq_left hi] using (hb i hi).abs
    · simpa only [g,ite_eq_right hi] using Bounded.const (X := Cfg) 0
  have hn (i : ℕ) (hi : i ∈ range n) (σ : Cfg) : 0 ≤ g i σ := by
    simp only [g,ite_eq_left hi,abs_nonneg]
  have hgd (i : ℕ) (hi : i ∈ range n) : DependsOn (g i) (zone o (scale t i) : Set Site) := by
    intro σ τ h
    simpa only [g,ite_eq_left hi] using congrArg abs (hd i hi h)
  have hAl (i : ℕ) (hi : i ∈ range n) : collar o (scale t i) ⊆ A :=
    fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  have hFd : DependsOn F (A : Set Site) := by
    intro σ τ h
    exact prod_congr rfl fun i hi => hgd i hi fun x hx =>
      h x (hAl i hi (zone_subset_collar _ _ hx))
  have hF (σ : Cfg) : F σ = |∏ i ∈ range n, b i σ| := by
    rw [abs_prod]
    exact prod_congr rfl fun i hi => ite_eq_left hi
  simp_rw [← hF]
  apply le_of_tendsto (tendsto_free_test hν (Bounded.prod (range n) hg) hFd)
  filter_upwards [eventually_ge_atTop A] with V hV
  refine (hcut ht o n (fun i hi => (hAl i hi).trans hV) g (fun i _ => (hg i).meas)
    hn (fun i _ => ⟨(hg i).bound.choose,fun σ => (le_abs_self _).trans ((hg i).bound.choose_spec σ)⟩)
    hgd).trans ?_
  have hl' (i : ℕ) (hi : i ∈ range n) :
      (∫ σ, g i σ ∂(free (collar o (scale t i))).toMeasure) ≤ η := by
    simpa only [g,ite_eq_left hi] using hl i hi
  calc
    _ ≤ C^n * ∏ _i ∈ range n, η := mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun i hi => integral_nonneg (hn i hi)) hl') (pow_nonneg hC₀.le _)
    _ = _ := by
      rw [prod_const,card_range,← mul_pow,mul_div_cancel₀ _ hC₀.ne']

/-- Index shell terms first by the shell and then by its local summand. -/
def decode {n k : ℕ} : Fin (n*k) ≃ Fin n × Fin k := finProdFinEquiv.symm

private theorem telescope_range (b : ℕ → ℝ) (n : ℕ) :
    1 - (∏ i ∈ range n, b i) = ∑ i ∈ range n, (∏ l ∈ range i, b l) * (1 - b i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,sum_range_succ,← ih]
    ring

theorem telescope {n k : ℕ} (b : ℕ → ℝ) (a : ℕ → Fin k → ℝ)
    (h : ∀ i ∈ range n, 1 - b i = ∑ j, a i j) :
    1 - (∏ i ∈ range n, b i) =
      ∑ q : Fin (n*k), (∏ l ∈ range (decode q).1.val, b l) * a (decode q).1.val (decode q).2 := by
  rw [telescope_range,← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin k, (∏ l ∈ range i.val, b l) * a i.val j := by
      apply sum_congr rfl
      intro i _
      rw [h i.val (mem_range.mpr i.isLt),mul_sum]
    _ = ∑ p : Fin n × Fin k, (∏ l ∈ range p.1.val, b l) * a p.1.val p.2 :=
      (Fintype.sum_prod_type (fun p : Fin n × Fin k => (∏ l ∈ range p.1.val, b l) * a p.1.val p.2)).symm
    _ = _ := (decode.sum_comp (fun p => (∏ l ∈ range p.1.val, b l) * a p.1.val p.2)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end

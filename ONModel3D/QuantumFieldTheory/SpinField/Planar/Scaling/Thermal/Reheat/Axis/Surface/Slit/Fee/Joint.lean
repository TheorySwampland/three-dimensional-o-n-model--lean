module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Reading.Weak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Before taking the mesh limit, fix a row. Each table on finitely
many bits has a convergent expectation by the cylinder probabilities.
This allows arbitrary bounded angular tests in that row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit

open Filter Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy Equator.Loop.Time
open Equator.Plane (Bit block block_mono data word)
open Light.Wave (restrictBits)
open Stress.Fixed.Gap.Report (Test)
open Equator.Arm.Opening.Guard (Weak)
open Lower.Reading (covariance covariance_gap covariance_of_cost covariance_data integral_table
  test_table approximate)
open scoped Topology

private theorem table_limit (β : Length.Band) {D : Finset Bit}
    (f : UniqueCFT.Entropy.Pattern D → ℝ) :
    Tendsto (fun n => ∫ σ, f (readPattern D (word σ)) ∂(sample β n).toMeasure) atTop
      (𝓝 (∫ σ, f (readPattern D (word σ)) ∂(XY.freeState β).toMeasure)) := by
  have he (ν : ProbabilityMeasure (SpinConfiguration 2)) :
      (∫ σ, f (readPattern D (word σ)) ∂ν.toMeasure) =
        ∑ p, UniqueCFT.Entropy.weight (data ν) p * f p := by
    rw [integral_table (data ν) f,Equator.Plane.data,ProbabilityMeasure.toMeasure_map]
    have hm : Measurable (readPattern D) := Measurable.of_eval fun _ => measurable_pi_apply _
    exact (integral_map Equator.Plane.measurable_word.aemeasurable
      ((measurable_of_countable f).comp hm).aestronglyMeasurable).symm
  simp_rw [he]
  exact tendsto_finsetSum _ fun p _ => (Plane.weight_limit β p).mul_const _

private theorem row_covariance (β : Length.Band) (A B : Finset Sweep.Site) (j k : ℕ)
    (f : UniqueCFT.Entropy.Pattern (block j A) → ℝ)
    (g : UniqueCFT.Entropy.Pattern (block k B) → ℝ) :
    let F := fun σ => f (readPattern (block j A) (word σ))
    let G := fun σ => g (readPattern (block k B) (word σ))
    Tendsto (fun n => covariance (sample β n).toMeasure F G) atTop
      (𝓝 (covariance (XY.freeState β).toMeasure F G)) := by
  intro F G
  let W := A ∪ B
  let l := max j k
  let F₀ (p : UniqueCFT.Entropy.Pattern (block l W)) := f (restrictBits
    (block_mono (le_max_left j k) (subset_union_left : A ⊆ W)) p)
  let G₀ (p : UniqueCFT.Entropy.Pattern (block l W)) := g (restrictBits
    (block_mono (le_max_right j k) (subset_union_right : B ⊆ W)) p)
  exact (table_limit β (fun p => F₀ p * G₀ p)).sub
    ((table_limit β f).mul (table_limit β g))

private theorem cost_large (b : ℕ → Length.Band) (A B : ℕ → Finset Sweep.Site)
    (i : ℕ) (hd : Disjoint (A i) (B i)) {δ : ℝ} (hδ : 0 < δ)
    (hfail : ¬ Weak (XY.freeState (b i)) (Equator.Prior.flat (A i)) (Equator.Prior.flat (B i)) δ) :
    ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      (δ/4)^2/54 < Patch.cost b (fun i _ => A i) (fun i _ => B i) (i,n,k) := by
  unfold Weak at hfail
  push Not at hfail
  obtain ⟨f,g,hmf,hmg,hAf,hBg,hbf,hbg,hbad⟩ := hfail
  change δ < |covariance (XY.freeState (b i)).toMeasure f g| at hbad
  let η := δ/32
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨j,F,hF,hf⟩ := approximate (XY.freeState (b i)) (A i) hmf hAf hbf hη
  obtain ⟨l,G,hG,hg⟩ := approximate (XY.freeState (b i)) (B i) hmg hBg hbg hη
  let f' σ := F (readPattern (block j (A i)) (word σ))
  let g' σ := G (readPattern (block l (B i)) (word σ))
  have hft : Test f 1 := ⟨hmf,fun σ => (abs_of_nonneg (hbf σ).1).trans_le (hbf σ).2⟩
  have hgt : Test g 1 := ⟨hmg,fun σ => (abs_of_nonneg (hbg σ).1).trans_le (hbg σ).2⟩
  have htri (a b : ℝ) : |a| ≤ |a-b|+|b| := by
    simpa only [sub_add_cancel] using (abs_add_le (a-b) b)
  have hlarge : δ < |covariance (XY.freeState (b i)).toMeasure f' g'| + 4*η := by
    have hgap := covariance_gap (XY.freeState (b i)).toMeasure hft hgt (test_table hF) (test_table hG)
    have ht := htri (covariance (XY.freeState (b i)).toMeasure f g) (covariance (XY.freeState (b i)).toMeasure f' g')
    linarith only [hbad,ht,hgap,hf,hg]
  filter_upwards [(row_covariance (b i) (A i) (B i) j l F G).eventually
      (Metric.ball_mem_nhds _ (show 0 < 3*η by positivity)),
    Equator.Plane.Limit.eventually_layer (A i), Equator.Plane.Limit.eventually_layer (B i)] with n hv hA hB
  filter_upwards [eventually_ge_atTop j, eventually_ge_atTop l] with k hj hl
  apply lt_of_not_ge
  intro hc
  rw [Patch.cost_of_disjoint b (A := fun i _ => A i) (B := fun i _ => B i) i n k hd] at hc
  let Fk (p : UniqueCFT.Entropy.Pattern (block k (A i))) := F (restrictBits (block_mono hj le_rfl) p)
  let Gk (p : UniqueCFT.Entropy.Pattern (block k (B i))) := G (restrictBits (block_mono hl le_rfl) p)
  have hu : block k (A i) ∪ block k (B i) ⊆ block k (Equator.Plane.layer n) :=
    union_subset (block_mono le_rfl hA) (block_mono le_rfl hB)
  have hsmall := covariance_of_cost (data (sample (b i) n)) (Equator.Plane.block_disjoint k hd) hu
    (by positivity : 0 ≤ δ/4) (hc.trans (by nlinarith [sq_nonneg (δ/4)]))
    Fk Gk (fun p => hF _) (fun p => hG _)
  change |covariance (data (sample (b i) n)).toMeasure
    (fun ω => Fk (readPattern (block k (A i)) ω))
    (fun ω => Gk (readPattern (block k (B i)) ω))| ≤ δ/4 at hsmall
  rw [covariance_data] at hsmall
  change |covariance (sample (b i) n).toMeasure f' g'| ≤ δ/4 at hsmall
  have ht := htri (covariance (XY.freeState (b i)).toMeasure f' g') (covariance (sample (b i) n).toMeasure f' g')
  rw [abs_sub_comm] at ht
  rw [Real.dist_eq] at hv
  change |covariance (sample (b i) n).toMeasure f' g' - covariance (XY.freeState (b i)).toMeasure f' g'| < 3*η at hv
  dsimp [η] at hv hlarge
  linarith only [hδ,hv,hlarge,ht,hsmall]

/-- Transfer a small joint-record cost on the scale-volume-digit mesh to
a uniform covariance bound for every pair of bounded angular tests. -/
theorem weak (b : ℕ → Length.Band) {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    (hV : (V : Filter Light.Index) ≤ Light.mesh U)
    (A B : ℕ → Finset Sweep.Site) (hd : ∀ᶠ i in U, Disjoint (A i) (B i))
    {δ : ℝ} (hδ : 0 < δ)
    (hcost : ∀ᶠ p : Light.Index in V,
      Patch.cost b (fun i _ => A i) (fun i _ => B i) p ≤ (δ/4)^2/54) :
    ∀ᶠ i in U, Weak (XY.freeState (b i)) (Equator.Prior.flat (A i)) (Equator.Prior.flat (B i)) δ := by
  by_contra h
  have hfreq : ∃ᶠ i in U, ¬ Weak (XY.freeState (b i)) (Equator.Prior.flat (A i)) (Equator.Prior.flat (B i)) δ := by
    simpa only [Filter.Frequently,not_not] using h
  have hbad : ∀ᶠ p : Light.Index in Light.mesh U,
      (δ/4)^2/54 < Patch.cost b (fun i _ => A i) (fun i _ => B i) p := by
    apply Light.eventually_mesh.mpr
    filter_upwards [hd,Ultrafilter.frequently_iff_eventually.mp hfreq] with i hi hweak
    exact cost_large b A B i hi hδ hweak
  obtain ⟨p,h₁,h₂⟩ := (hcost.and (hbad.filter_mono hV)).exists
  exact (not_lt_of_ge h₁) h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Reading.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Reading.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Statement
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Limit

/-! A cost bound along the digit mesh controls arbitrary true angle
tests of the two separated planar records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Reading

open Filter Finset MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Plane (block block_mono data sample word)
open Light.Wave (restrictBits)
open Stress.Fixed.Gap.Report (Test)
open Arm.Opening.Guard (Weak)

private theorem cost_large {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (A B : ℕ → Finset Sweep.Site)
    (i : ℕ) (hd : Disjoint (A i) (B i)) {δ : ℝ} (hδ : 0 < δ)
    (hfail : ¬ Weak ν (Prior.flat (A i)) (Prior.flat (B i)) δ) :
    ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      (δ/4)^2/54 < Light.Patch.cost (fun i _ => A i) (fun i _ => B i) (i,n,k) := by
  unfold Weak at hfail
  push Not at hfail
  obtain ⟨f,g,hmf,hmg,hAf,hBg,hbf,hbg,hbad⟩ := hfail
  change δ < |covariance ν.toMeasure f g| at hbad
  let η := δ/32
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨j,F,hF,hf⟩ := approximate ν (A i) hmf hAf hbf hη
  obtain ⟨l,G,hG,hg⟩ := approximate ν (B i) hmg hBg hbg hη
  let f' σ := F (readPattern (block j (A i)) (word σ))
  let g' σ := G (readPattern (block l (B i)) (word σ))
  have hft : Test f 1 := ⟨hmf,fun σ => (abs_of_nonneg (hbf σ).1).trans_le (hbf σ).2⟩
  have hgt : Test g 1 := ⟨hmg,fun σ => (abs_of_nonneg (hbg σ).1).trans_le (hbg σ).2⟩
  have htri (a b : ℝ) : |a| ≤ |a-b|+|b| := by
    simpa only [sub_add_cancel] using (abs_add_le (a-b) b)
  have hlarge : δ < |covariance ν.toMeasure f' g'| + 4*η := by
    have hgap := covariance_gap ν.toMeasure hft hgt (test_table hF) (test_table hG)
    have ht := htri (covariance ν.toMeasure f g) (covariance ν.toMeasure f' g')
    linarith only [hbad,ht,hgap,hf,hg]
  filter_upwards [eventually_covariance hν (A i) (B i) j l F G hF hG hη,
    Plane.Limit.eventually_layer (A i), Plane.Limit.eventually_layer (B i)] with n hv hA hB
  filter_upwards [eventually_ge_atTop j, eventually_ge_atTop l] with k hj hl
  apply lt_of_not_ge
  intro hc
  rw [Light.Patch.cost_of_disjoint (A := fun i _ => A i) (B := fun i _ => B i) i n k hd] at hc
  let Fk (p : UniqueCFT.Entropy.Pattern (block k (A i))) := F (restrictBits (block_mono hj le_rfl) p)
  let Gk (p : UniqueCFT.Entropy.Pattern (block k (B i))) := G (restrictBits (block_mono hl le_rfl) p)
  have hu : block k (A i) ∪ block k (B i) ⊆ block k (Plane.layer n) :=
    union_subset (block_mono le_rfl hA) (block_mono le_rfl hB)
  have hsmall := covariance_of_cost (data (sample n)) (Plane.block_disjoint k hd) hu
    (by positivity : 0 ≤ δ/4) (hc.trans (by nlinarith [sq_nonneg (δ/4)]))
    Fk Gk (fun p => hF _) (fun p => hG _)
  change |covariance (data (sample n)).toMeasure
    (fun ω => Fk (readPattern (block k (A i)) ω))
    (fun ω => Gk (readPattern (block k (B i)) ω))| ≤ δ/4 at hsmall
  rw [covariance_data] at hsmall
  change |covariance (sample n).toMeasure f' g'| ≤ δ/4 at hsmall
  have ht := htri (covariance ν.toMeasure f' g') (covariance (sample n).toMeasure f' g')
  rw [abs_sub_comm] at ht
  change |covariance (sample n).toMeasure f' g' - covariance ν.toMeasure f' g'| ≤ 3*η at hv
  dsimp [η] at hv hlarge
  linarith only [hδ,hv,hlarge,ht,hsmall]

/-- Transfer a small joint-record cost on the scale-volume-digit mesh to
a uniform covariance bound for every pair of bounded angular tests. -/
theorem weak {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    (hV : (V : Filter Light.Index) ≤ Light.mesh U)
    (A B : ℕ → Finset Sweep.Site) (hd : ∀ᶠ i in U, Disjoint (A i) (B i))
    {δ : ℝ} (hδ : 0 < δ)
    (hcost : ∀ᶠ p : Light.Index in V,
      Light.Patch.cost (fun i _ => A i) (fun i _ => B i) p ≤ (δ/4)^2/54) :
    ∀ᶠ i in U, Weak ν (Prior.flat (A i)) (Prior.flat (B i)) δ := by
  by_contra h
  have hfreq : ∃ᶠ i in U, ¬ Weak ν (Prior.flat (A i)) (Prior.flat (B i)) δ := by
    simpa only [Filter.Frequently,not_not] using h
  have hbad : ∀ᶠ p : Light.Index in Light.mesh U,
      (δ/4)^2/54 < Light.Patch.cost (fun i _ => A i) (fun i _ => B i) p := by
    apply Light.eventually_mesh.mpr
    filter_upwards [hd,Ultrafilter.frequently_iff_eventually.mp hfreq] with i hi hweak
    exact cost_large hν A B i hi hδ hweak
  obtain ⟨p,h₁,h₂⟩ := (hcost.and (hbad.filter_mono hV)).exists
  exact (not_lt_of_ge h₁) h₂


theorem weak_of_subset {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    (hV : (V : Filter Light.Index) ≤ Light.mesh U)
    (A B P Q : ℕ → Finset Sweep.Site) (hd : ∀ᶠ i in U, Disjoint (A i) (B i))
    (hP : ∀ᶠ i in U, P i ⊆ A i) (hQ : ∀ᶠ i in U, Q i ⊆ B i)
    {δ : ℝ} (hδ : 0 < δ)
    (hcost : ∀ᶠ p : Light.Index in V,
      Light.Patch.cost (fun i _ => A i) (fun i _ => B i) p ≤ (δ/4)^2/54) :
    ∀ᶠ i in U, Weak ν (Prior.flat (P i)) (Prior.flat (Q i)) δ := by
  filter_upwards [weak hν hV A B hd hδ hcost,hP,hQ] with i hi hp hq
  intro f g hmf hmg hf hg hbf hbg
  exact hi f g hmf hmg (hf.mono (Finset.coe_subset.mpr (Prior.Square.flat_mono hp)))
    (hg.mono (Finset.coe_subset.mpr (Prior.Square.flat_mono hq))) hbf hbg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Reading
end

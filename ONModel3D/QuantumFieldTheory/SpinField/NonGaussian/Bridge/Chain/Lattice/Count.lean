module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Scale.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Free

/-! Signed labels as multiplicities of positive and negative legs. A word in a finite free box is at most the free state value, and at separated positions it is at most a constant times the product of the units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open StatisticalMechanics.PhaseDiagram.XY
open Harmonic (Label kernel norm norm_pos)
open Harmonic.Scale (Control Restricted Gap)
open Long.Profile (Selected gain)
open Sector (residual)
open scoped Topology
variable {ι I : Type} [Fintype ι] [Fintype I] [DecidableEq I]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {η C t : ℝ}

def up : Label → ℕ
  | .plus => 1
  | .doublePlus => 2
  | _ => 0

def down (a : Label) : ℕ := up a.flip

/-- Multiplicity of the positive legs at each site. -/
def pos (q : ι → Label) (x : ι → I) : I → ℕ := ∑ i, up (q i) • Pi.single (x i) 1
def neg (q : ι → Label) (x : ι → I) : I → ℕ := ∑ i, down (q i) • Pi.single (x i) 1

theorem monomial_total (k : ι → ℕ) (x : ι → I) :
    Current.monomial evaluation (∑ i, k i • Pi.single (x i) 1) = ∏ i, evaluation (x i) ^ k i := by
  classical
  suffices ∀ s : Finset ι, Current.monomial evaluation (∑ i ∈ s, k i • Pi.single (x i) 1) =
      ∏ i ∈ s, evaluation (x i) ^ k i from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Current.monomial]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,Current.monomial_mul,ih]
    congr 1
    rw [← Pi.single_smul,smul_eq_mul,mul_one,Current.monomial_single]

theorem atom_counts (x : Site) (a : Label) :
    Label.atom x a = evaluation x ^ up a / evaluation x ^ down a := by
  cases a <;> simp [Label.atom,up,down,Label.flip]

theorem word_le (hν : IsFreeBoundaryState betaChi ν) (q : ι → Label) (x : ι → ↥Λ) :
    residual (freeGraph betaChi_pos.le Λ) 1 (pos q x) (neg q x) ≤
      Harmonic.value ν q fun i => (x i).val := by
  classical
  rw [Sector.residual_one]
  refine (Occupation.full hν _).trans_eq ?_
  rw [Harmonic.value]
  congr 1
  rw [pos,neg,monomial_total,monomial_total,map_div,map_prod,map_prod,Harmonic.product,← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [map_pow,map_pow,Arm.relabel_evaluation,atom_counts]

/-- Uniform word bound at the radii covered by the scale estimate. -/
theorem separated_le_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν)
    (hc : Restricted ν η C P) (hC : 0 < C)
    (ht : 0 < t) (ht' : t ≤ 1) (ι : Type) [Fintype ι] :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop, P n → ∀ x : ι → Site, Gap x (t*(2:ℝ)^n) →
      ∀ q : ι → Label, Harmonic.value ν q x ≤ K * norm ν (2^n) q := by
  let D := C * (((Fintype.card ι:ℝ)+1)/t)^(gain η)
  have hD : 0 < D := by positivity
  refine ⟨(max 1 D)^Fintype.card ι,one_le_pow₀ (le_max_left _ _),?_⟩
  filter_upwards [hc.separated (ι := ι) ht ht'] with n hn hs x hx q
  have h := hn hs x hx q
  have hp := norm_pos hν (2^n) q
  rw [kernel,div_le_iff₀ hp] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
  rw [Harmonic.scale,← Finset.card_univ,← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun i _ => (Label.unit_pos _ (Real.sqrt_pos.mpr hD) hD).le) fun i _ => ?_
  have h₁ : Real.sqrt D ≤ max 1 D := by
    rw [Real.sqrt_le_iff]
    have hm := le_max_left 1 D
    exact ⟨by positivity,(le_max_right 1 D).trans (by nlinarith only [hm])⟩
  cases q i
  · exact h₁
  · exact h₁
  · exact le_max_right _ _
  · exact le_max_right _ _

/-- One constant bounds all words with a given number of separated labels. -/
theorem separated_le (hν : IsFreeBoundaryState betaChi ν) (hc : Control ν η C) (hC : 0 < C)
    (ht : 0 < t) (ht' : t ≤ 1) (ι : Type) [Fintype ι] :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop, Selected ν η n → ∀ x : ι → Site, Gap x (t*(2:ℝ)^n) →
      ∀ q : ι → Label, Harmonic.value ν q x ≤ K * norm ν (2^n) q :=
  separated_le_on (P := Selected ν η) hν hc hC ht ht' ι

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end

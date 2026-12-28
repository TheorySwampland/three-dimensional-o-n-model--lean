module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Sample

/-! Three finite tables on any overlapping supports. Distinct
white labels allow both repeated sites and already pinned spins.
Only the plan average of the total mass of avoiding ordinary walks
enters the information estimate. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open UniqueCFT.Entropy (cmi)
open Ramp.White (Tag labels)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
namespace General

variable {Λ S U : Finset Site} {c : Site} {r n k : ℕ} {C ν D M T X H P : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {Ω : Type} [MeasurableSpace Ω] {ρ : ProbabilityMeasure Ω}

/-- Nominal weights belong to the common unit X. -/
structure Spec (Λ U : Finset Site) (L R Y : Finset Tag) (T : ℝ) : Prop where
  left : ∀ j ∈ L, j.1 ∈ U
  right : ∀ j ∈ R, j.1 ∈ U
  base : ∀ j ∈ Y, j.1 ∈ Λ
  priceL : Limited L T
  priceR : Limited R T
  priceY : Limited Y T
  distinct : Disjoint L R
  freshL : Disjoint Y L
  freshR : Disjoint Y R

def cross (μ : ProbabilityMeasure (SpinConfiguration 2)) (X : ℝ) (S : Finset Site)
    (L R Y : Finset Tag) :=
  cmi (Ramp.White.H μ X) (L.image Sum.inr) (labels S Y) (R.image Sum.inr)

theorem finite (a : Calibration μ D C ν) (hM : 0 ≤ M)
    (σ : SpinConfiguration 2) (hx : 0 < X) (hp : 2 * (T/X) ≤ M / boxSum μ r)
    (L R Y : Finset Tag) (spec : Spec Λ U L R Y T) (hr : 1 ≤ r)
    (hv : move c (box (20*r)) ⊆ Λ) (hu : U ⊆ move c (box (7*r)))
    (hh : 1 ≤ H) (hn : 1 ≤ (n:ℝ) * (Overlap.exponent ν-1))
    (ht : S ⊆ Λ) (hs : ∃ R : Finset (Site × Site), S = R.biUnion rect ∧ R.card ≤ k) :
    cross (volumeLaw betaChi Λ 0 σ) X S L R Y ≤ factor C ν D M / ((r:ℝ)+1)^6 *
      (H^(n+1) * totalMiss μ U U S Λ + Overlap.cost ν k * (r:ℝ)^6 / H) := by
  have hU : U ⊆ Λ := by
    intro x h
    exact hv (in_cube.mpr ((in_cube.mp (hu h)).trans (by
      exact_mod_cast (show 7*r ≤ 20*r by omega))))
  have hl (j) (hj : j ∈ L) : j.1 ∈ Λ := hU (spec.left j hj)
  have he (j) (hj : j ∈ R) : j.1 ∈ Λ := hU (spec.right j hj)
  have hd : Disjoint (L.image (Sum.inr : Tag → Ramp.Label)) (R.image Sum.inr) :=
    by
      refine disjoint_left.mpr fun j hj hk => ?_
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      obtain ⟨y,hy,he'⟩ := mem_image.mp hk
      exact disjoint_left.mp spec.distinct hx (Sum.inr.inj he' ▸ hy)
  rw [cross,cmi_excess _ _ hd, (Layout.of_table Y X spec.base).excess_eq
    (Layout.of_table L X hl) (Layout.of_table R X he) σ betaChi_pos.le ht
      spec.freshL spec.freshR spec.distinct]
  exact comparison (table Y X spec.base) (table L X hl) (table R X he)
    a hM (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (fun x => (table_price spec.base hx spec.priceY x).trans hp)
    (fun x => (table_price hl hx spec.priceL x).trans hp)
    (fun x => (table_price he hx spec.priceR x).trans hp)
    (fun i => spec.left _ i.1.property) (fun i => spec.right _ i.1.property)
    hr hv hu hh hn hs

def budget (C ν D M : ℝ) (k n : ℕ) (H P : ℝ) :=
  factor C ν D M * (H^(n+1) * 125^2 * P + Overlap.cost ν k / H)

/-- The base table, either auxiliary label set, and the true
record are all allowed to vary with the plan. -/
theorem average (a : Calibration μ D C ν) (hM : 0 ≤ M)
    (σ : SpinConfiguration 2) (hx : 0 < X) (hp : 2 * (T/X) ≤ M / boxSum μ r)
    (L R Y : Ω → Finset Tag) (A : Ω → Finset Site)
    (spec : ∀ t, Spec Λ U (L t) (R t) (Y t) T) (hr : 1 ≤ r)
    (hv : move c (box (20*r)) ⊆ Λ) (hu : U ⊆ move c (box (7*r)))
    (hh : 1 ≤ H) (hn : 1 ≤ (n:ℝ) * (Overlap.exponent ν-1))
    (ht : ∀ t, A t ⊆ Λ)
    (hs : ∀ t, ∃ R : Finset (Site × Site), A t = R.biUnion rect ∧ R.card ≤ k)
    (hP : 0 ≤ P) (w : Mean μ ρ U U A Λ r P)
    (hi : Integrable (fun t => cross (volumeLaw betaChi Λ 0 σ) X
      (A t) (L t) (R t) (Y t)) ρ.toMeasure) :
    (∫ t, cross (volumeLaw betaChi Λ 0 σ) X (A t) (L t) (R t) (Y t) ∂ρ.toMeasure) ≤
      budget C ν D M k n H P := by
  let Z := factor C ν D M / ((r:ℝ)+1)^6
  let d := Overlap.cost ν k
  have hc : 0 ≤ Z := div_nonneg (factor_nonneg a.profile.one) (by positivity)
  have hd : 0 < d := Overlap.cost_pos a.profile.lower a.profile.upper k
  have ht' : Integrable (fun t => Z * (H^(n+1) * totalMiss μ U U (A t) Λ +
      d * (r:ℝ)^6 / H)) ρ.toMeasure :=
    ((w.finite.const_mul _).add (integrable_const _)).const_mul _
  refine (integral_mono hi ht' (fun t => finite a hM σ hx hp _ _ _ (spec t)
    hr hv hu hh hn (ht t) (hs t))).trans ?_
  rw [integral_const_mul,integral_add (w.finite.const_mul _) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left w.bound (by positivity)) le_rfl) hc) ?_
  let F := H^(n+1) * 125^2 * P + d / H
  have hf : 0 ≤ F := by unfold F; positivity
  calc
    _ = Z * F * (r:ℝ)^6 := by unfold F; ring
    _ ≤ Z * F * ((r:ℝ)+1)^6 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) _)
      (mul_nonneg hc hf)
    _ = _ := by
      change factor C ν D M / ((r:ℝ)+1)^6 * F * ((r:ℝ)+1)^6 = factor C ν D M * F
      rw [mul_right_comm,div_mul_cancel₀ _ (by positivity)]

end General

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

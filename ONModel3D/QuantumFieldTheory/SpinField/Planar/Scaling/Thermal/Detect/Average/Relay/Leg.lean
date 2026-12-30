module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Layer.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Energy

/-! An ambient free state for the parent update, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Wick

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Wick

section

variable {β : ℝ}

open Finset MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.PhaseDiagram.XY
open NonGaussian (twoPoint)

open Stress.Fixed.Construction.WallGate (first last)
open Stress.Fixed.Gap.Screen.Dose (K_eq K_le_free)
open Stiffness.Slab (act kernel)
open FixedCenter.Large.Wick (matching matching_empty matching_eq matching_insert)
open FixedCenter.Large.Plane (re_points im_points)
open Magnetic (Tag)
open Magnetic.Signs (leg)
open scoped InnerProductSpace

variable {T : Finset Site} {β : ℝ} {ι : Type} [DecidableEq ι]

theorem inner_translate {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : Row β ν) (x y : Site) :
    (∫ σ, ⟪(σ x).val, (σ y).val⟫_ℝ ∂ν.toMeasure) = NonGaussian.twoPoint ν (y - x) := by
  have h := hν.stationary x
  have hc : Continuous fun σ : SpinConfiguration 2 => ⟪(σ 0).val, (σ (y - x)).val⟫_ℝ :=
    (continuous_apply 0).subtypeVal.inner (continuous_apply (y - x)).subtypeVal
  rw [NonGaussian.twoPoint]
  conv_rhs => rw [← h.map_eq, integral_map h.measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [add_zero, add_sub_cancel]

variable [Coupling β] in
theorem crest_pair {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : Row β ν) (o : ↥T) {j l : Magnetic.Tag} (hj : j.2.1 ⊆ T) (hl : l.2.1 ⊆ T) :
    (∑ i : ↥T, |coeff j i| * ∑ k : ↥T, |coeff l k| * Stiffness.Slab.kernel (N := 2) 0 1 (Stress.Fixed.Construction.WallGate.first o) (Stress.Fixed.Construction.WallGate.last o)
        (freeCoupling β T T) (fun k : ↥T => push β T k.val) i k) ≤
      |j.2.2| / j.2.1.card * (|l.2.2| / l.2.1.card) *
        ∑ x ∈ j.2.1, ∑ y ∈ l.2.1, ∫ σ, ⟪(σ x).val, (σ y).val⟫_ℝ ∂ν.toMeasure := by
  have hk (i k : ↥T) : Stiffness.Slab.kernel (N := 2) 0 1 (Stress.Fixed.Construction.WallGate.first o) (Stress.Fixed.Construction.WallGate.last o) (freeCoupling β T T)
      (fun k : ↥T => push β T k.val) i k ≤ NonGaussian.twoPoint ν (k.val - i.val) := by
    rw [← Stress.Fixed.Gap.Screen.Dose.K_eq (Stress.Fixed.Construction.WallGate.first o) (Stress.Fixed.Construction.WallGate.last o) (freeCoupling β T T) (push β T)]
    exact Gap.Screen.Dose.K_le_free hν o (freeCoupling_nonneg (coupling_pos β).le T T) (fun _ => le_rfl)
      (push_nonneg (coupling_pos β).le T) i k
  have hs (i : ↥T) : (∑ k : ↥T, |coeff l k| * NonGaussian.twoPoint ν (k.val - i.val)) =
      |l.2.2| / l.2.1.card * ∑ y ∈ l.2.1, NonGaussian.twoPoint ν (y - i.val) := by
    simp only [abs_coeff]
    exact coeff_sum (j := (l.1, l.2.1, |l.2.2|)) hl fun y => NonGaussian.twoPoint ν (y - i.val)
  have ho : (∑ i : ↥T, |coeff j i| * ∑ k : ↥T, |coeff l k| * NonGaussian.twoPoint ν (k.val - i.val)) =
      |j.2.2| / j.2.1.card * (|l.2.2| / l.2.1.card) *
        ∑ x ∈ j.2.1, ∑ y ∈ l.2.1, NonGaussian.twoPoint ν (y - x) := by
    simp only [hs, abs_coeff j]
    rw [coeff_sum (j := (j.1, j.2.1, |j.2.2|)) hj fun x =>
      |l.2.2| / l.2.1.card * ∑ y ∈ l.2.1, NonGaussian.twoPoint ν (y - x), ← mul_sum, mul_assoc]
  simp only [inner_translate hν]
  rw [← ho]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (hk i k) (abs_nonneg _)) (abs_nonneg _)

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics PhaseDiagram


open Magnetic (Tag)
open Stress.Fixed.Construction.WallGate (first last)
open Stiffness.Slab (kernel)
open FixedCenter.Large.Wick (matching matching_empty matching_eq matching_insert)
open scoped InnerProductSpace

variable [Coupling β] in
theorem wall {ν : Channel.State} (hν : Row β ν)
    {T : Finset Site} {A : Finset Magnetic.Tag} (ha : ∀ j ∈ A, j.2.1 ⊆ T)
    {m : Magnetic.Tag → ℝ} {B : Magnetic.Tag → Magnetic.Tag → ℝ}
    (hm : ∀ j ∈ A, |j.2.2| / j.2.1.card *
      (∑ x ∈ j.2.1, ∫ σ, (σ x).val 0 ∂(updateLaw β T PhaseDiagram.XY.aligned).toMeasure) ≤ m j)
    (hB : ∀ j ∈ A, ∀ k ∈ A, |j.2.2| / j.2.1.card * (|k.2.2| / k.2.1.card) *
      (∑ x ∈ j.2.1, ∑ y ∈ k.2.1, ∫ σ, ⟪(σ x).val, (σ y).val⟫_ℝ ∂ν.toMeasure) ≤ B j k)
    (hB' : ∀ j k, B j k = B k j)
    (τ : Channel.Field) :
    Magnetic.Signs.WordBound (updateLaw β T τ) A m B := by
  intro ι _ S t k ht
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · have he (i : ι) (hi : i ∈ S) : (t i).2.1 = ∅ := subset_empty.mp (ha _ (ht i hi))
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp [FixedCenter.Large.Wick.matching_empty]
    · have h₀ (σ : Channel.Field) : ∏ x ∈ S, Magnetic.Signs.leg (t x) (k x) σ = 0 := by
        refine prod_eq_zero hi ?_
        rw [Magnetic.Signs.leg, Relay.reading_apply, he i hi, sum_empty, mul_zero]
      simp only [h₀, integral_zero, abs_zero]
      refine matching_nonneg (fun i j => hB' _ _) S (fun i hi => ?_) fun i hi j hj => ?_
      · have h := hm _ (ht i hi)
        rwa [he i hi, sum_empty, mul_zero] at h
      · have h := hB _ (ht i hi) _ (ht j hj)
        rwa [he i hi, sum_empty, mul_zero] at h
  · let o : ↥T := ⟨x, hx⟩
    refine (wall_le (coupling_pos β).le o τ S t k fun i hi => ha _ (ht i hi)).trans
      (crest_matching (coupling_pos β).le o t S (fun i hi => ?_) (fun i hi j hj => ?_)
        fun i j => hB' _ _)
    · rw [crest_single o t (ha _ (ht i hi))]
      exact hm _ (ht i hi)
    · exact (crest_pair hν o (ha _ (ht i hi)) (ha _ (ht j hj))).trans
        (hB _ (ht i hi) _ (ht j hj))

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Wick
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Relay

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics LayerBridge.Surface


variable {η : ProbabilityMeasure (SpinConfiguration 2)} {U V Λ : Finset Site}

variable (β) in
def FreeExterior (η : ProbabilityMeasure (SpinConfiguration 2)) (V : Finset Site) : Prop :=
  Row β η ∨
    ∃ (Λ : Finset Site) (σ : SpinConfiguration 2), V ⊆ Λ ∧ η = volumeLaw β Λ 0 σ

theorem FreeExterior.full (h : Row β η) (V : Finset Site) :
    FreeExterior β η V := Or.inl h

theorem FreeExterior.finite (h : V ⊆ Λ) (σ : SpinConfiguration 2) :
    FreeExterior β (volumeLaw β Λ 0 σ) V := Or.inr ⟨Λ, σ, h, rfl⟩

theorem FreeExterior.mono (h : FreeExterior β η V) (hu : U ⊆ V) : FreeExterior β η U := by
  rcases h with h | ⟨Λ, σ, hΛ, rfl⟩
  · exact .full h U
  exact .finite (hu.trans hΛ) σ

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface


variable {μ ν : ProbabilityMeasure (SpinConfiguration 2)} {D Λ : Finset Site}

variable (β) in
/-- Everything required from the reference away from the wired
approximation. In particular, exterior spins need not be symmetric. -/
structure Reference (ν μ : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset Site) : Prop where
  inside : LayerBridge.Surface.InRegion β D μ
  pair : ∀ F ⊆ D, PairBound μ ν F
  centered : ∀ F ⊆ D, ∀ a, Centered μ F a

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay
end

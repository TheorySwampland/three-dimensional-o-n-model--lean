module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Law
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Stabilizer
import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Buffered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Probabilities of events of finite words. An event of an inner box
that is invariant under the common flip nearly decouples from every
event outside a larger box, for each law read from the critical spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Critical Finset MeasureTheory NonGaussian Reference StatisticalMechanics
open Equator.Window.Ramp.Budget.Trial.Relay (turn turn_rotate)
open Meet.Reading (project fiber)
open Recovery.Letter (Sensor Word)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

section
variable {A : Type} [Fintype A] [MeasurableSpace A] {S T : Finset Site} (q : Letters A)

/-- The probability of an event of the word on S. -/
def chance (S : Finset Site) (Γ : Set (↥S → A)) : ℝ := ∑ y with y ∈ Γ, entries q S y

theorem chance_eq (Γ : Set (↥S → A)) :
    chance q S Γ = ∑ y, entries q S y * if y ∈ Γ then 1 else 0 := by
  simp only [chance,sum_filter,mul_ite,mul_one,mul_zero]

theorem chance_nonneg (Γ : Set (↥S → A)) : 0 ≤ chance q S Γ :=
  sum_nonneg fun _ _ => measureReal_nonneg

theorem chance_mono {Γ O : Set (↥S → A)} (h : Γ ⊆ O) : chance q S Γ ≤ chance q S O :=
  sum_le_sum_of_subset_of_nonneg (fun _ hy => mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp hy).2⟩)
    fun _ _ _ => measureReal_nonneg

variable [MeasurableSingletonClass A]

theorem chance_pull (h : S ⊆ T) (Γ : Set (↥S → A)) :
    chance q T {y | project h y ∈ Γ} = chance q S Γ := by
  have hs := sum_fiberwise_of_maps_to (s := univ.filter fun y : ↥T → A => project h y ∈ Γ)
    (g := project h) (t := univ.filter (· ∈ Γ))
    (fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩) (entries q T)
  refine hs.symm.trans (sum_congr rfl fun x hx => ?_)
  refine Eq.trans ?_ (fiber q.toMeasure h x)
  rw [filter_filter]
  refine sum_congr (filter_congr fun y _ => ⟨And.right,fun hy => ⟨?_,hy⟩⟩) fun _ _ => rfl
  rw [hy]
  exact (mem_filter.mp hx).2
end

variable {A : Type} [Fintype A] {c : Site} {L : ℕ}

theorem mass_flip {ν : ProbabilityMeasure Ω} {β : ℝ} (hν : IsFreeBoundaryState β ν)
    (P : Sensor A c L) {e : A ≃ A} (he : Flips P e) {N : ℕ} (y : Word A N) :
    P.mass ν (fun i => e (y i)) = P.mass ν y := by
  let U := StatisticalMechanics.PhaseDiagram.XY.spinMul (-1)
  have hr := congrArg ProbabilityMeasure.toMeasure
    (StatisticalMechanics.PhaseDiagram.rotate_free U hν)
  have hm := (P.weight_test (fun i => e (y i))).1
  have h := integral_map (μ := ν.toMeasure)
    (StatisticalMechanics.PhaseDiagram.rotateConfig U).measurable.aemeasurable
    hm.aestronglyMeasurable
  rw [← ProbabilityMeasure.toMeasure_map] at h
  change (∫ σ, P.weight (fun i => e (y i)) σ
    ∂(StatisticalMechanics.PhaseDiagram.rotateLaw U ν).toMeasure) = _ at h
  rw [hr] at h
  refine h.trans (integral_congr_ae (ae_of_all _ fun σ => ?_))
  change P.weight (fun i => e (y i)) (StatisticalMechanics.PhaseDiagram.rotateConfig U σ) = _
  rw [← turn_rotate]
  exact prod_congr rfl fun i _ => he σ i.val (y i)

theorem chance_correlation : ∃ γ : ℝ, 2 < γ ∧ γ < 3 ∧ ∀ p : ℕ, 2 ≤ p → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (ν : ProbabilityMeasure Ω), IsFreeBoundaryState betaChi ν →
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] (q : Letters A)
        {c : Site} {L : ℕ} (P : Sensor A c L) (e : A ≃ A), Flips P e →
        (∀ N (v : Word A N), P.mass ν v = entries q (box N) v) →
        ∀ (n m N : ℕ), 1 ≤ n → n ≤ m → ∀ (hN : box n ⊆ box N) (Γ : Set (↥(box n) → A)),
          (∀ y, (fun i => e (y i)) ∈ Γ ↔ y ∈ Γ) → ∀ O : Set (Word A N),
          ReadsOn (fun i => ¬ i.val ∈ box m) (fun y => if y ∈ O then 1 else 0) →
          chance q (box N) ({y | project hN y ∈ Γ} ∩ O) ≤
            2 * chance q (box n) Γ * chance q (box N) O +
              C * ((2*(n:ℝ)+1)/(2*(m:ℝ)+1))^γ * chance q (box N) O^(1-1/(p:ℝ)) := by
  obtain ⟨γ,hγ,hγ',h⟩ := letter_correlation
  refine ⟨γ,hγ,hγ',fun p hp => ?_⟩
  obtain ⟨C,hC,hc⟩ := h p hp
  refine ⟨C,hC,?_⟩
  intro ν hν A _ _ _ q c L P e he hq n m N hn hnm hN Γ hΓ O hO
  have hi (B : Set (Word A N)) (y : Word A N) :
      0 ≤ (if y ∈ B then (1:ℝ) else 0) ∧ (if y ∈ B then (1:ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  let B : Set (Word A N) := {y | project hN y ∈ Γ}
  have ht := hc ν hν P e he n m hn hnm (N := N) (fun y => if y ∈ B then 1 else 0)
    (fun y => if y ∈ O then 1 else 0) (fun y => (hi B y).1) (fun y => (hi B y).2) (by
      intro y z h
      have : project hN y = project hN z := funext fun i => h ⟨i.val,hN i.property⟩ i.property
      change (if project hN y ∈ Γ then (1:ℝ) else 0) = if project hN z ∈ Γ then 1 else 0
      rw [this]) (fun y => by
      change (if (fun i => e (project hN y i)) ∈ Γ then (1:ℝ) else 0) =
        if project hN y ∈ Γ then 1 else 0
      simp only [hΓ]) (fun y => (hi O y).1) (fun y => (hi O y).2) hO
  have hb (y : Word A N) : ((if y ∈ B then (1:ℝ) else 0) * if y ∈ O then 1 else 0) =
      @ite ℝ (y ∈ B ∩ O) (Classical.propDecidable _) 1 0 := by
    by_cases h₁ : y ∈ B <;> by_cases h₂ : y ∈ O <;> simp [h₁,h₂]
  simp only [hq,hb] at ht
  rw [← chance_pull q hN Γ,chance_eq,chance_eq,chance_eq]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end

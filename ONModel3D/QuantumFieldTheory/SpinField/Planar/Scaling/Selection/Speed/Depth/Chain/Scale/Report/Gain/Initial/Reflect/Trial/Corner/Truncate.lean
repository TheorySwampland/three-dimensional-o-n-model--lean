module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Calibration.Loss
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Ring

/-! Discarding all cells far from one site changes its increment
by a mixed difference. The true mean of its truncated absolute value
is exponentially small in the retained radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band (domain)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

/-- Uniform approximation by the restriction to one window. -/
def Truncates (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L)
    (t n R : ℕ) (E : ℝ) : Prop :=
  ∀ i ∈ box n, ∀ T ⊆ box R, (∫ q, loss (increment P (Carrier.extend q.1) T i q.2 -
    increment P (Carrier.extend q.1) (T ∩ move i (box t)) i q.2) ∂samples ν p P R) ≤ E

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem increment_mixed (P : Sensor A 0 L) (hT : T ⊆ box R) (i : Site) (W : Finset Site)
    (hi : i ∈ W) (x : Word A R) (σ : Ω) :
    increment P (Carrier.extend x) T i σ - increment P (Carrier.extend x) (T ∩ W) i σ =
      mixedFree P x T {i} (T \ W) σ := by
  have hd : Disjoint ({i} : Finset Site) (T \ W) := by
    rw [disjoint_singleton_left]
    exact fun h => (mem_sdiff.mp h).2 hi
  have he := mixed_load P (Carrier.extend x) hT hd σ
  have he₁ : T \ (T \ W) = T ∩ W := by ext j; simp only [mem_sdiff,mem_inter]; tauto
  have he₂ : T \ ({i} ∪ (T \ W)) = (T ∩ W).erase i := by
    ext j
    simp only [mem_sdiff,mem_inter,mem_union,mem_erase,mem_singleton]
    tauto
  rw [restrict_extend,mixedLoad,sdiff_singleton_eq_erase,he₁,he₂] at he
  rw [he,increment,increment]
  ring

theorem increment_truncation (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ C c : ℝ, 0 < δ₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L R t n : ℕ} {P : Sensor A 0 L} {p : Reference.Letters A} {κ δ : ℝ},
      Reported ν p P κ δ → δ ≤ δ₀ → 16 ≤ t → n+t ≤ R →
      Truncates ν p P t n R (C*(1+(t:ℝ))^2*Real.exp (-(c*t))) := by
  obtain ⟨δ₀,C,c,hδ₀,hC,hc,hcmp⟩ := mixed_mean hν Current.bounded_twist
  refine ⟨δ₀,C,c,hδ₀,hC,hc,?_⟩
  intro A _ _ _ _ L R t n P p κ δ h hδ ht hR i hi T hT
  by_cases hmem : i ∈ T
  · have hw : move i (box t) ⊆ box R := by
      intro j hj
      refine (box_mem_iff _ _).mpr fun a => ?_
      have ha := (box_mem_iff _ _).mp hi a
      have hb := abs_le.mp (in_window.mp hj a)
      omega
    have hh : i ∈ move i (box t) := in_window.mpr fun _ => by simp
    have hm := hcmp h.positive h.floor (h.records R) ht T {i} (T \ move i (box t))
      (singleton_subset_iff.mpr hmem)
      (fun j hj => (mem_singleton.mp hj).symm ▸ small_window h hδ ht hw)
      (fun j hj k hk h' => by
        have ha : k ∈ move j (box (t-4)) := h'
        have hb : k ∈ move j (box t) := in_window.mpr fun a =>
          (in_window.mp ha a).trans (by exact_mod_cast Nat.sub_le t 4)
        exact (mem_sdiff.mp hk).2 ((mem_singleton.mp hj) ▸ hb))
    simp only [card_singleton,Nat.cast_one,one_mul] at hm
    simp only [increment_mixed P hT i _ hh,loss]
    exact hm
  have he : i ∉ T ∩ move i (box t) := fun hg => hmem (mem_inter.mp hg).1
  simp only [increment_notMem P _ hmem,increment_notMem P _ he,sub_self,loss_zero,integral_zero]
  exact mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end

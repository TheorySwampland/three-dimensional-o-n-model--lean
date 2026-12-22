module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Column.Price

/-! The occupation inputs on a pristine interior. The endpoint
measure need not be a probability and all visits use the same radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open MeasureTheory Encounter NearLeg Threshold
open Charge.Tail (radius radius_sub radius_le)
open Dipole.Label (Far)

open Weak Bridge.Arm StatisticalMechanics.PhaseDiagram.XY

variable {Ω : Type} [MeasurableSpace Ω]

structure Flow (F : Clock Ω) (μ : Site → Measure Ω) (J : State)
    (A : Finset Site) (w : Site) (a : ℝ) : Prop where
  radius : 0 ≤ a
  total : ∀ t ∈ A, incoming μ t = a * J.pair t w
  first : ∀ x ∈ A, ∀ t ∈ A, (∫ s, F.w x s ∂μ t) = a * J.visit x w t / 2
  odd : ∀ t ∈ A, ∀ {m : ℕ}, Odd m → ∀ x : Fin m → Site, (∀ i, x i ∈ A) →
    ∀ B : ℝ, 0 ≤ B → (∀ X Y, (List.ofFn x).Perm (X++Y) → X.length = Y.length + 1 →
      a * J.read (Weak.source X Y w t) ≤ B) → (∫ s, ∏ i, F.w (x i) s ∂μ t) ≤ B

variable {F : Clock Ω} {μ : Site → Measure Ω} {J : State} {A : Finset Site}
  {w t x : Site} {a : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem visit_product (J : State) (x w t : Site) :
    J.visit x w t ≤ 2 * J.pair x w * J.pair x t := by
  have h := J.plain (evaluation x ^ 2 / (evaluation w * evaluation t)) x [x] [w,t]
    (by simp only [sq,labels_cons,labels_nil,mul_one])
  simp only [Dipole.Label.cut_cons,Dipole.Label.cut_nil,labels_cons,labels_nil,mul_one,
    add_zero] at h
  unfold State.pair at h ⊢
  exact h.trans_eq (by ring)

theorem Flow.one_le (g : Flow F μ J A w a) (h : Interior ν J A)
    (hx : x ∈ A) (ht : t ∈ A) : (∫ s, F.w x s ∂μ t) ≤ incoming μ x := by
  rw [g.first _ hx _ ht,g.total _ hx]
  have hv := (h.pair _ hx _ ht).trans
    ((le_abs_self _).trans (StatisticalMechanics.PhaseDiagram.abs_spinTwoPoint_le_one ν _))
  have hu := (visit_product J x w t).trans
    (mul_le_of_le_one_right (mul_nonneg zero_le_two (show 0 ≤ J.pair x w from J.nonneg _)) hv)
  linarith only [mul_le_mul_of_nonneg_left hu g.radius]

variable [∀ t, IsFiniteMeasure (μ t)] {B : Finset Site} {M ρ Z : ℝ} {i : ℕ} {o : Site}

theorem Flow.sum (g : Flow F μ J A w a) (hb : B ⊆ A) (M : ℝ) :
    ∑ x ∈ B, charge J w a M B x = 2 * row F μ B 1 + mass μ B * M := by
  simp only [charge,Finset.sum_add_distrib,row,mass,Clock.first]
  congr 1
  · rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [g.first x (hb hx) t (hb ht)]; ring
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [g.total x (hb hx)]

theorem Flow.due_sum (g : Flow F μ J A w a) (hν : IsFreeBoundaryState betaChi ν)
    (hz : First ν ρ F μ A Z) (hZ : 1 ≤ Z) (hb : block o i ⊆ A) :
    ∑ x ∈ block o i, due J w a (duration ν ρ i) (block o i) x ≤
      3 * Z * mass μ (block o i) := by
  have hm := duration_pos hν ρ i
  simp only [due,← Finset.sum_div,g.sum hb]
  rw [div_le_iff₀ hm]
  linarith only [hz o i hb,mul_le_mul_of_nonneg_right hZ
    (mul_nonneg (mass_nonneg μ (block o i)) hm.le)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Compress.Quantize

/-! A prediction using a report and a fixed outer ring. The joint
error tests the local spins and one arbitrary finite function of
the report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open scoped Classical Topology

namespace Compress

structure Response (K : Set Site) (Ω T : Type) [MeasurableSpace Ω] [Fintype T] where
  read : T → Ω × Patch.Spin → ℝ
  measurable : ∀ i, Measurable (read i)
  split : ∀ w, Split (fun i σ => read i (w,σ))
  ring : ∀ w i, DependsOn (fun σ => read i (w,σ)) K

variable {Ω I S T : Type} [MeasurableSpace Ω] [Fintype S] [Fintype T]
    {K A Y : Set Site} {b : Ω → S} {g : Patch.Spin → T} {F : S → T → Reading}
    {d : ℝ} {ρ : Measure (Ω × Patch.Spin)} {ν : I → Measure Ω} {key : Patch.Spin → I}

namespace Response

variable (r : Response K Ω T)

def score (g : Patch.Spin → T) (F : S → T → Reading) (s : S) (q : Ω × Patch.Spin) :=
  (F s (g q.2) q.2 - ∑ i, F s i q.2 * r.read i q)/2

omit [Fintype S] in
theorem score_bound (g : Patch.Spin → T) (hf : ∀ s i σ, |F s i σ| ≤ 1)
    (s) (q : Ω × Patch.Spin) : |r.score g F s q| ≤ 1 := by
  rw [score,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_one (by norm_num : (0:ℝ) < 2)]
  exact (abs_sub ..).trans ((add_le_add (hf _ _ _)
    ((r.split q.1).bound q.2 (fun i => hf s i q.2))).trans_eq (by norm_num))

omit [Fintype S] in
theorem score_on (hg : DependsOn g Y) (hf : ∀ s i, DependsOn (F s i) A)
    (hk : K ⊆ A) (s : S) (w : Ω) : DependsOn (fun σ => r.score g F s (w,σ)) (A ∪ Y) := by
  intro σ τ h
  have hd (i) := (hf s i).mono Set.subset_union_left h
  have hr (i) := (r.ring w i).mono (hk.trans Set.subset_union_left) h
  simp only [score,hg.mono Set.subset_union_right h,hd]
  exact congrArg (fun x => (F s (g τ) τ - x)/2)
    (Finset.sum_congr rfl fun i _ => congrArg (F s i τ * ·) (hr i))

variable [MeasurableSpace T] [MeasurableSingletonClass T]

omit [Fintype S] in
theorem score_measurable (hg : Measurable g) (hf : ∀ s i, Measurable (F s i)) (s : S) :
    Measurable (r.score g F s) := by
  have h : Measurable (fun q : T × Patch.Spin => F s q.1 q.2) :=
    measurable_from_prod_countable_right (hf s)
  exact ((h.comp ((hg.comp measurable_snd).prodMk measurable_snd)).sub
    (Finset.measurable_fun_sum _ fun i _ =>
      ((hf s i).comp measurable_snd).mul (r.measurable i))).div_const 2

theorem joint_measurable [MeasurableSpace S] [MeasurableSingletonClass S]
    (hg : Measurable g) (hb : Measurable b) (hf : ∀ s i, Measurable (F s i)) :
    Measurable (fun q : Ω × Patch.Spin => r.score g F (b q.1) q) := by
  have h : Measurable (fun z : S × (Ω × Patch.Spin) => r.score g F z.1 z.2) :=
    measurable_from_prod_countable_right (r.score_measurable hg hf)
  exact h.comp ((hb.comp measurable_fst).prodMk measurable_id)

end Response

def Predicts (ρ : Measure (Ω × Patch.Spin)) (A K Y : Set Site) (d : ℝ) : Prop :=
  ∀ {T : Type} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (g : Patch.Spin → T), Measurable g → DependsOn g Y →
    ∃ r : Response K Ω T, ∀ {S : Type} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
      (b : Ω → S), Measurable b → ∀ F : S → T → Reading,
      (∀ s i, Measurable (F s i)) → (∀ s i, DependsOn (F s i) A) →
      (∀ s i σ, |F s i σ| ≤ 1) → |∫ q, r.score g F (b q.1) q ∂ρ| ≤ d

def Models (ρ : Measure (Ω × Patch.Spin)) (A : Set Site) (key : Patch.Spin → I)
    (ν : I → Measure Ω) (d : ℝ) : Prop :=
  ∀ f : Ω × Patch.Spin → ℝ, Measurable f → (∀ q, |f q| ≤ 1) →
    (∀ w, DependsOn (fun σ => f (w,σ)) A) →
      |(∫ q, f q ∂ρ) - ∫ σ, ∫ w, f (w,σ) ∂ν (key σ) ∂vacuum| ≤ d

end Compress

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end

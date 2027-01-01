module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Price

/-! Common localization constants can be chosen for all nodes used in any fixed homogeneous extraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

namespace Posterior

open MeasureTheory Filter Finset NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers posterior)
open Actual.Update.Dual (Priced reading reading_apply)
open Actual.Update.Ring (Step input span)
open Actual.Reverse (Row Test normAt lift)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d k n M N : ℕ} {K : Channel (width m) A} {p q : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ C D ρ : ℝ}

set_option maxHeartbeats 750000

open Meet.Green (discount discount_pos)

variable {X : Type} [NormedAddCommGroup X] {l : Filter ℕ} {R : ℕ → ℕ}
    {u v : ℕ → ℕ → Letters A} {U W : ℕ → X → ℕ → Rule A}


def Uniform (l : Filter ℕ) (R : ℕ → ℕ) (u v : ℕ → ℕ → Letters A)
    (k : ℕ) (U : ℕ → X → ℕ → Rule A) :=
  ∃ r a P : ℕ, 2 ≤ r ∧ ∃ c > (0:ℝ), ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
    ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s,
      Paid (u s i) (v s i) k r a P c (C*discount γ (i-R s)) (U s x i)

namespace Uniform

theorem zero (hk : 0 < k) : Uniform (X := X) l R u v k 0 := by
  have : Fact (1 ≤ (k:ℝ≥0∞)) := ⟨by exact_mod_cast hk⟩
  refine ⟨2,0,0,le_rfl,1,one_pos,fun γ _ =>
    ⟨1,one_pos,Eventually.of_forall fun s _ _ i _ => ?_⟩⟩
  have hh := discount_pos γ ((i:ℤ)-R s)
  constructor
  · intro n N hn f
    simp only [Pi.zero_apply,← test_norm _ k,map_zero,norm_zero]
    exact mul_nonneg (by positivity) (Reverse.normAt_nonneg ..)
  intro n M N hn hs hm f
  simp only [restrict,Pi.zero_apply,map_zero,sub_zero,← test_norm _ k,norm_zero]
  exact mul_nonneg (by positivity) (Reverse.normAt_nonneg ..)

theorem add (h : Uniform l R u v k U) (g : Uniform l R u v k W) (hk : 0 < k) :
    Uniform l R u v k (U + W) := by
  obtain ⟨r,a,P,hr,c,hc,h⟩ := h
  obtain ⟨t,b,Q,_,d,hd,g⟩ := g
  refine ⟨max r t,max a b,max P Q,hr.trans (le_max_left ..),min c d,lt_min hc hd,fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := h γ hγ
  obtain ⟨D,hD,g⟩ := g γ hγ
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [h,g] with s h g x hx i hi
  rw [add_mul]
  exact ((h x hx i hi).mono (le_max_left ..) (le_max_left ..) (le_max_left ..)
    (min_le_left ..) (mul_pos hC (discount_pos ..)) le_rfl).add
    ((g x hx i hi).mono (le_max_right ..) (le_max_right ..) (le_max_right ..)
      (min_le_right ..) (mul_pos hD (discount_pos ..)) le_rfl) hk

theorem scale (h : Uniform l R u v k U) (hk : 0 < k) (t : ℝ) :
    Uniform l R u v k (t • U) := by
  by_cases h₀ : t = 0
  · rw [h₀,zero_smul]
    exact zero hk
  obtain ⟨r,a,P,hr,c,hc,h⟩ := h
  refine ⟨r,a,P,hr,c,hc,fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := h γ hγ
  refine ⟨|t| * C,mul_pos (abs_pos.mpr h₀) hC,?_⟩
  filter_upwards [h] with s h x hx i hi
  rw [mul_assoc]
  exact (h x hx i hi).scale hk t

theorem sum {I : Type} {J : Finset I} {F : I → ℕ → X → ℕ → Rule A}
    (hk : 0 < k) (h : ∀ i ∈ J, Uniform l R u v k (F i)) :
    Uniform l R u v k (∑ i ∈ J, F i) := by
  induction J using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero hk
  | insert i J hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj))) hk

end Uniform

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end

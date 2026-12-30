module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Outer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Bound
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Functions of the spins which are sums of translation differences by
one cell and of a rest with moments of order one. The potentials of the
differences are bounded and local, their size is not controlled. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open scoped Classical
local notation "Ω" => SpinConfiguration 2

/-- A bounded function of the spins in one box. -/
structure Supported (R : ℕ) (F : Ω → ℝ) : Prop where
  measurable : Measurable F
  bounded : ∃ B, ∀ σ, |F σ| ≤ B
  depends : DependsOn F (box R : Set Site)

variable {R S s : ℕ} {F G : Ω → ℝ} {ν : ProbabilityMeasure Ω} {C D : ℕ → ℝ}

namespace Supported

theorem zero (R : ℕ) : Supported R fun _ => 0 :=
  ⟨measurable_const,⟨0,fun _ => abs_zero.le⟩,fun _ _ _ => rfl⟩

theorem mono (h : Supported R F) (hR : R ≤ S) : Supported S F :=
  ⟨h.measurable,h.bounded,fun _ _ hx => h.depends fun x hh => hx x (Critical.Cut.box_subset hR hh)⟩

theorem add (h : Supported R F) (g : Supported R G) : Supported R fun σ => F σ + G σ := by
  obtain ⟨B,hB⟩ := h.bounded
  obtain ⟨B',hB'⟩ := g.bounded
  exact ⟨h.measurable.add g.measurable,⟨B+B',fun σ => (abs_add_le _ _).trans
    (add_le_add (hB σ) (hB' σ))⟩,fun _ _ hx => by rw [h.depends hx,g.depends hx]⟩

theorem mul (h : Supported R F) (a : ℝ) : Supported R fun σ => a * F σ := by
  obtain ⟨B,hB⟩ := h.bounded
  exact ⟨h.measurable.const_mul a,⟨|a| * B,fun σ => (abs_mul ..).trans_le
    (mul_le_mul_of_nonneg_left (hB σ) (abs_nonneg a))⟩,fun _ _ hx => by rw [h.depends hx]⟩

theorem sub (h : Supported R F) (g : Supported R G) : Supported R fun σ => F σ - G σ := by
  simpa only [neg_one_mul,← sub_eq_add_neg] using h.add (g.mul (-1))

theorem sum {I : Type*} (t : Finset I) {F : I → Ω → ℝ} (h : ∀ i ∈ t, Supported R (F i)) :
    Supported R fun σ => ∑ i ∈ t, F i σ := by
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero R
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self i t)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem logZ {a b : Site} (h : ∀ j, -(R:ℤ) ≤ a j ∧ b j ≤ R) : Supported R (logZ (cuboid a b)) := by
  refine ⟨measurable_logZ _,⟨_,logZ_bound _⟩,fun σ τ hx => ?_⟩
  have hf (x : Site) (hi : ∀ j, a j ≤ x j ∧ x j ≤ b j) (η : Pattern 2 (cuboid a b)) :
      fillRegion (cuboid a b) σ η x = fillRegion (cuboid a b) τ η x := by
    by_cases hm : x ∈ cuboid a b
    · simp only [fillRegion,dite_eq_left hm]
    · simp only [fillRegion,dite_eq_right hm]
      refine hx x ((StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun j => ?_)
      exact ⟨(h j).1.trans (hi j).1,(hi j).2.trans (h j).2⟩
  unfold Carrier.logZ
  refine congrArg Real.log (integral_congr_ae (.of_forall fun η => ?_))
  rw [weight_fill,weight_fill]
  refine congrArg (fun t => Real.exp (betaChi * t)) (sum_congr rfl fun e he => ?_)
  have hin (x : Site) : x ∈ cuboid a b ↔ ∀ j, a j < x j ∧ x j < b j := by
    simp only [cuboid,Fintype.mem_piFinset,mem_Ioo]
  have hs : (target e) e.2 = e.1 e.2 + 1 := by simp [target]
  have ho (j : Fin 3) (hj : j ≠ e.2) : (target e) j = e.1 j := by simp [target,hj]
  have hb : (∀ j, a j ≤ e.1 j ∧ e.1 j ≤ b j) ∧ ∀ j, a j ≤ (target e) j ∧ (target e) j ≤ b j := by
    rcases mem_incident.mp he with hi | hi <;> have h₁ := (hin _).mp hi <;>
      refine ⟨fun j => ?_,fun j => ?_⟩ <;> have h₂ := h₁ j <;> by_cases hj : j = e.2 <;>
      first
        | (have h₃ := ho j hj; omega)
        | (subst hj; omega)
  rw [hf _ hb.1]
  exact congrArg (fun z => inner ℝ _ (z : Spin 2).val) (hf _ hb.2 η)

end Supported

/-- One step of a cell in the direction j. -/
@[expose] def jump (s : ℕ) (j : Fin 3) : Site := Pi.single j (s:ℤ)

/-- The translation difference of the three potentials. -/
@[expose] def flux (s : ℕ) (G : Fin 3 → Ω → ℝ) (σ : Ω) : ℝ :=
  ∑ j, (G j (StatisticalMechanics.shift (jump s j) σ) - G j σ)

@[expose] def Slack (ν : ProbabilityMeasure Ω) (s R : ℕ) (C : ℕ → ℝ) (F : Ω → ℝ) : Prop :=
  ∃ G : Fin 3 → Ω → ℝ, (∀ j, Supported R (G j)) ∧ Tame ν.toMeasure C fun σ => F σ - flux s G σ

namespace Slack

theorem of_tame (h : Tame ν.toMeasure C F) : Slack ν s R C F :=
  ⟨fun _ _ => 0,fun _ => Supported.zero R,by simpa only [flux,sub_self,sum_const_zero,sub_zero] using h⟩

theorem mono (h : Slack ν s R C F) (hR : R ≤ S) (hC : ∀ k, 1 ≤ k → C k ≤ D k) : Slack ν s S D F := by
  obtain ⟨G,hG,ht⟩ := h
  exact ⟨G,fun j => (hG j).mono hR,ht.mono hC⟩

theorem add (h : Slack ν s R C F) (g : Slack ν s R D G) :
    Slack ν s R (fun k => C k + D k) fun σ => F σ + G σ := by
  obtain ⟨U,hU,ht⟩ := h
  obtain ⟨V,hV,hv⟩ := g
  refine ⟨fun j σ => U j σ + V j σ,fun j => (hU j).add (hV j),?_⟩
  convert ht.add hv using 2 with σ
  simp only [flux,sum_sub_distrib,sum_add_distrib]
  ring

theorem mul (h : Slack ν s R C F) (a : ℝ) : Slack ν s R (fun k => |a| * C k) fun σ => a * F σ := by
  obtain ⟨U,hU,ht⟩ := h
  refine ⟨fun j σ => a * U j σ,fun j => (hU j).mul a,?_⟩
  convert ht.mul a using 2 with σ
  simp only [flux,← mul_sub,← mul_sum]

theorem neg (h : Slack ν s R C F) : Slack ν s R C fun σ => -F σ := by
  simpa only [neg_one_mul,abs_neg,abs_one,one_mul] using h.mul (-1)

theorem flux_one {U : Ω → ℝ} (hU : Supported R U) (hC : ∀ k, 0 ≤ C k) (j : Fin 3) :
    Slack ν s R C fun σ => U (StatisticalMechanics.shift (jump s j) σ) - U σ := by
  refine ⟨fun i => if i = j then U else fun _ => 0,fun i => ?_,?_⟩
  · dsimp only
    split_ifs
    · exact hU
    · exact Supported.zero R
  · convert Tame.zero (μ := ν.toMeasure) hC using 2 with σ
    have h (i : Fin 3) : (if i = j then U else fun _ => 0) (StatisticalMechanics.shift (jump s i) σ) -
        (if i = j then U else fun _ => 0) σ =
        if i = j then U (StatisticalMechanics.shift (jump s j) σ) - U σ else 0 := by
      by_cases hi : i = j
      · subst i
        simp
      · simp [hi]
    simp only [flux,h,sum_ite_eq',mem_univ,ite_true,sub_self]

theorem sum {I : Type*} (t : Finset I) {w : I → ℝ} {F : I → Ω → ℝ} {W : ℝ} (hC : ∀ k, 0 ≤ C k)
    (hW : ∑ i ∈ t, |w i| ≤ W) (h : ∀ i ∈ t, Slack ν s R C (F i)) :
    Slack ν s R (fun k => W * C k) fun σ => ∑ i ∈ t, w i * F i σ := by
  have hs : Slack ν s R (fun k => (∑ i ∈ t, |w i|) * C k) fun σ => ∑ i ∈ t, w i * F i σ := by
    clear hW
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty,zero_mul] using of_tame (Tame.zero fun _ => le_rfl)
    | insert i t hi ih =>
      simp only [Finset.sum_insert hi,add_mul]
      exact ((h i (mem_insert_self i t)).mul (w i)).add (ih fun j hj => h j (mem_insert_of_mem hj))
  exact hs.mono le_rfl fun k _ => mul_le_mul_of_nonneg_right hW (hC k)

end Slack

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end

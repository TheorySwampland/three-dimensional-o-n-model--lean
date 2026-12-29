module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed exponential budget on a short square suffices for crossing the time axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Set Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open Light (Index Patch)
open Light.Plane (rectangle samplePoint step Whole)
open Light.Frequency (displaced displacedSample order)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The square may shrink when the allowed exponential growth rate shrinks.
All rates in the interpolation test are measured relative to that square. -/
def SparseEstimate (hν : IsFreeBoundaryState betaChi ν) : Prop :=
  ∀ (a b : ℂ) (δ : ℝ), 0 < δ → ∀ ε : ℝ, 0 < ε →
    ∃ (s : ℕ) (h : ℝ), 0 < s ∧ 0 < h ∧ h ≤ 1/8 ∧
      ∀ K : ℝ, 0 < K → ∀ᶠ r : ℝ in atTop,
      ∀ B E : Finset Sweep.Site, Inside a b r B → Outside a b δ r E →
        ∀ T S, Light.Edge.Fixed hν B K T → Light.Edge.Fixed hν E K S →
          ∀ x y : Whole ν, ‖x‖ ≤ K → ‖y‖ ≤ K →
            Interpolation hν s (⌊r⌋₊+1) h h (2*h) (ε*h) T S x y

open Crossing (core Grid Fast Slow core_subset core_open core_connected box_compact)

private def Model (ε r : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Crossing.box 0 1 1) ∧
    (∀ z ∈ Crossing.box 0 1 1, ‖f z‖ ≤ Real.exp (ε*r)) ∧
    ∀ j : ℕ, 0 < j → (j:ℝ) ≤ r → ‖f (((j:ℝ)*r⁻¹:ℝ):ℂ)‖ ≤ Real.exp (-r)

private theorem edge :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ r : ℝ in atTop, ∀ f : ℂ → ℂ, Model ε r f →
      ∀ z ∈ Crossing.box (1/8) (1/8) (1/2), ‖f z‖ ≤ Real.exp (-δ*r) := by
  let ι := {p : (ℝ × ℝ) × (ℂ → ℂ) // Model p.1.1 p.1.2 p.2}
  let V := comap (fun i : ι => i.val.1) ((𝓝[>] (0:ℝ)).curry (atTop : Filter ℝ))
  let r (i : ι) := i.val.1.2
  let F (i : ι) := i.val.2
  have hr : Tendsto r V atTop := by
    refine tendsto_atTop.mpr fun a => eventually_comap.mpr (eventually_curry_iff.mpr ?_)
    refine .of_forall fun ε => ?_
    filter_upwards [eventually_ge_atTop a] with x hx i hi
    exact hx.trans_eq (congrArg Prod.snd hi.symm)
  have hs : Slow V r F (Crossing.box 0 1 1) := by
    intro ε hε
    apply eventually_comap.mpr
    apply eventually_curry_iff.mpr
    filter_upwards [Ioo_mem_nhdsGT hε] with e he
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx i hi z hz
    exact (i.property.2.1 z hz).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ((congrArg Prod.fst hi).le.trans he.2.le)
        (hx.trans_eq (congrArg Prod.snd hi.symm))))
  have hg : Grid V r F 1 := by
    refine ⟨1,one_pos,.of_forall fun i j hj hjr => ?_⟩
    rw [one_mul] at hjr
    simpa only [neg_mul,one_mul] using i.property.2.2 j hj hjr
  have hh : ∀ᶠ i in V, DifferentiableOn ℂ (F i) (core 0 1 1) :=
    .of_forall fun i => i.property.1.mono (core_subset _ _ _)
  have hx : ((1/8:ℝ):ℂ) ∈ core 0 1 1 := by norm_num [Crossing.core]
  have hk : Crossing.box (1/8) (1/8) (1/2) ⊆ core 0 1 1 :=
    fun _ hz => ⟨(by norm_num : (0:ℝ) < 1/8).trans_le hz.1,
      hz.2.1.trans_lt (by norm_num),hz.2.2.trans_lt (by norm_num)⟩
  obtain ⟨δ,hδ,hEdge⟩ := hg.fast hr (core_open _ _ _) (core_connected _ _ _)
    (hs.mono (core_subset _ _ _)) hh (by norm_num : (0:ℝ) < 1/8) (by norm_num) hx
    (box_compact _ _ _) hk
  obtain ⟨ε,he,hε⟩ :=
    ((eventually_curry_iff.mp (eventually_comap.mp hEdge)).and self_mem_nhdsWithin).exists
  refine ⟨ε,δ,hε,hδ,?_⟩
  filter_upwards [he] with x hx f hf
  exact hx (⟨((ε,x),f),hf⟩ : ι) rfl

/-- One fixed growth budget works for every rescaled crossing. -/
theorem edge_budget :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ r : ℝ in atTop, ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Crossing.box 0 1 1) →
      (∀ z ∈ Crossing.box 0 1 1, ‖f z‖ ≤ Real.exp (β*r)) →
      (∀ j : ℕ, 0 < j → (j:ℝ) ≤ r → ‖f (((j:ℝ)*r⁻¹:ℝ):ℂ)‖ ≤ Real.exp (-r)) →
      ∀ z ∈ Crossing.box (1/8) (1/8) (1/2), ‖f z‖ ≤ Real.exp (-(2*β)*r) := by
  obtain ⟨ε,δ,hε,hδ,he⟩ := edge
  let β := min ε (δ/2)
  have hb : β ≤ ε := min_le_left _ _
  have hd : 2 * β ≤ δ := by linarith only [show β ≤ δ/2 from min_le_right _ _]
  refine ⟨β,lt_min hε (half_pos hδ),?_⟩
  filter_upwards [he,eventually_ge_atTop (0:ℝ)] with r hr hr₀ f hf h hg z hz
  have h' : Model ε r f := ⟨hf,fun x hx => (h x hx).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hb hr₀)),hg⟩
  exact (hr f h' z hz).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) hr₀))

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end

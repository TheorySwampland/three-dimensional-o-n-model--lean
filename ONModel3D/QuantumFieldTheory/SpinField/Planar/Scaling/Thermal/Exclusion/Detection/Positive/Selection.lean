module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Preparation

/-! Select one kernel on each lattice, for a prescribed finite table
of vectors and all reflection tests up to the current lattice index.
No uniform continuity in the volume is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open FixedCenter.Large.Projection (lift inner_lift)
open NonGaussian (betaChi)
open Wall (Observable predict vacuum)
open Mixing (reflection)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped InnerProductSpace Topology

open Selection.Threshold (Fiber)
open ContinuousLinearMap (adjoint)
open Mixing (distance)

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ} {a : κ → ℝ}
  {P : Fiber} {χ : P.Charge} {M : ℝ}

abbrev Operators (N : ι → ℕ) (a : κ → ℝ) :=
  (j : κ) → (i : ι) → Square.Map (size (a j) (N i))

abbrev Table (N : ι → ℕ) (a : κ → ℝ) :=
  (j : κ) → (i : ι) → Finset (Square.Space (size (a j) (N i)))

def tolerance (n : ℕ) : ℝ := 1 / (n+1 : ℝ)

theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity

theorem tolerance_zero (hn : Tendsto N l atTop) :
    Tendsto (fun i => tolerance (N i)) l (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp hn

structure Input (P : Fiber) (χ : P.Charge) (l : Filter ι) (m : Filter κ)
    (N : ι → ℕ) (a : κ → ℝ) (T : Operators N a) (M : ℝ) : Prop where
  operator : ∀ᶠ j in m, ∀ᶠ i in l, Preserves (T j i) ∧ ‖T j i‖ ≤ M
  radial : ∀ᶠ j in m,
    Expansion P χ l N (fun i => Square.wall (T j i)) (a j) M

def Fits {h : ℕ} (K : Kernel ↥(square h)) (T U : Square.Map h)
    (V : Finset (Square.Space h)) (n : ℕ) : Prop :=
  FiniteRank K ∧ Implements K U ∧ ‖U‖ ≤ ‖T‖ ∧ K.Bound ‖T‖ ∧
    ∀ v ∈ V, dist (U v) (T v) < tolerance n ∧
      dist (adjoint U v) (adjoint T v) < tolerance n

variable {T : Operators N a}

private theorem pick {h : ℕ} (T : Square.Map h) (V : Finset (Square.Space h)) (n : ℕ) :
    ∃ (K : Kernel ↥(square h)) (U : Square.Map h), Preserves T → 1 ≤ h →
      Fits K T U V n ∧ ∀ k ≤ n, dist (reflection (read h K) (read h K) (distance (2*h) k))
        (reflection (Square.wall T) (Square.wall T) (distance (2*h) k)) < tolerance n := by
  by_cases hT : Preserves T ∧ 1 ≤ h
  · obtain ⟨K,U,hf,hi,hb,hc,hv,hp⟩ := Square.finite hT.1 hT.2 V n (tolerance_pos n)
    exact ⟨K,U,fun _ _ => ⟨⟨hf,hi,hb,hc,hv⟩,hp⟩⟩
  · exact ⟨⟨fun _ => 0, continuous_const, fun _ => le_rfl⟩,0,
      fun h h' => (hT ⟨h,h'⟩).elim⟩

theorem Input.select (h : Input P χ l m N a T M) (hn : Tendsto N l atTop)
    (ha : ∀ᶠ j in m, 0 < a j) (V : Table N a) :
    ∃ (K : Family N a) (U : Operators N a), Preparation P χ l m N a K M ∧
      ∀ᶠ j in m, ∀ᶠ i in l, Fits (K j i) (T j i) (U j i) (V j i) (N i) := by
  choose K U hU using fun j i => pick (T j i) (V j i) (N i)
  have good : ∀ᶠ j in m, ∀ᶠ i in l, Preserves (T j i) ∧ ‖T j i‖ ≤ M ∧
      1 ≤ size (a j) (N i) := by
    filter_upwards [ha,h.operator] with j hj ho
    filter_upwards [ho,(size_large hj hn).eventually (eventually_ge_atTop 1)] with i hi hs
    exact ⟨hi.1,hi.2,hs⟩
  refine ⟨K,U,⟨?_,?_⟩,?_⟩
  · filter_upwards [good] with j hj
    filter_upwards [hj] with i hi
    intro f hf
    have hb := (hU j i hi.1 hi.2.2).1.2.2.2.1
    exact (hb f hf).trans (mul_le_mul_of_nonneg_right hi.2.1
      (integral_nonneg fun x => mul_self_nonneg _))
  · filter_upwards [good,h.radial] with j hj hr
    obtain ⟨x,hx,hk⟩ := hr
    refine ⟨x,hx,fun k => ?_⟩
    obtain ⟨D,hD,hlim⟩ := hk k
    refine ⟨D,hD,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
    filter_upwards [hj,hn.eventually (eventually_ge_atTop k),
      (tolerance_zero hn).eventually_lt_const (half_pos hε),
      Metric.tendsto_nhds.mp hlim _ (half_pos hε)] with i hi hki he ht
    have hc := (hU j i hi.1 hi.2.2).2 k hki
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hc.trans he) ht).trans_eq
      (add_halves ε))
  · filter_upwards [good] with j hj
    exact hj.mono fun i hi => (hU j i hi.1 hi.2.2).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end

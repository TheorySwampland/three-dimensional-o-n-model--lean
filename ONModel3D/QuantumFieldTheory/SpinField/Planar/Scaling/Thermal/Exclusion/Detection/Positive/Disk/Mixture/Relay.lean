module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Capture

/-! Conditional information and finite capture imply one-sided angular resampling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Mixture

open Split (Mask Core Base Outer Rim separate paste)
open CenterPlane (observed observed_le)
open scoped ENNReal

variable (S : Mask h)

/-- The initial bins have uniformly bounded cardinality. The output
space and the smoothing channel can vary with the mesh. -/
inductive Captured (S : Mask h) (M ε : ℝ) : Prop
  | intro {Y I : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] [Fintype I]
      (A : Channel ν) (b : Channel.Code ν I) (hc : (Fintype.card I:ℝ) ≤ M)
      (he : (∫ y, A.error b y ∂ν) ≤ ε) (hs : Channel.Screen S A ε) :
      Captured S M ε

variable {ι : Type*} {u : Ultrafilter ι} {d : ι → ℕ} {V : ∀ i, Mask (d i)}

def Relay (u : Ultrafilter ι) (V : ∀ i, Mask (d i)) : Prop :=
  ∀ ε > (0:ℝ), ∃ M ≥ (0:ℝ), ∀ᶠ i in u, Captured (V i) M ε

theorem Relay.resampling (ha : Relay u V) : Resampling u V := by
  intro ε he
  obtain ⟨M,hM,hm⟩ := ha (ε/4) (by positivity)
  let δ := (ε/4)/(2*Real.exp 1*(M+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hk : δ * (2*Real.exp 1*(M+1)) = ε/4 := div_mul_cancel₀ _ (by positivity)
  refine ⟨δ,hd,?_⟩
  filter_upwards [hm] with i hi
  obtain ⟨A,b,hc,he,hs⟩ := hi
  intro s _ hu hr
  exact (A.bound b hc he hs hu hd.le hr).trans
    (by linarith only [hk,mul_pos hd (Real.exp_pos 1)])

theorem Relay.reference (ha : Relay u V) (hd : ∀ i, 1 ≤ d i) :
    LowerTail u (fun i => (column (V i)).reference (hd i)) :=
  (ha.resampling.tight hd).lower

end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end

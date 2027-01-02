module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Calculus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Combination

/-! Keep the same concrete normal operator across all directions, together with its exact physical reading on each local arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family

open Filter Network Network.Flow MeasureTheory
open Acceleration.Start
open Acceleration.Start.Transfer (Pair Values)
open Acceleration.Start.Transfer.Shell (Root)
open Acceleration.Start.Seam (Reading Represents)
open Letter.Period.Magnetic (N)
open scoped Classical Topology NNReal

variable {V B κ : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : V → B} {F : Frame κ} {a : Wide} {c r u : ℝ}

def Realizes (δ : V → B) (F : Frame κ) (u r : ℝ) (a : Wide) (c : ℝ)
    (L : V → Reading) : Prop :=
  ∃ D : V → ℝ → Seam.Operator, Across δ D ∧
    (∀ i t, Seam.Law F u r a (D i t)) ∧ ∀ i, Represents F u r a c (D i) (L i)

namespace Realizes

variable {L M : V → Reading}

theorem add (h : Realizes δ F u r a c L) (k : Realizes δ F u r a c M) :
    Realizes δ F u r a c (fun i t p W => L i t p W + M i t p W) := by
  obtain ⟨D,hD,h₁,h₂⟩ := h
  obtain ⟨E,hE,h₃,h₄⟩ := k
  refine ⟨fun i t => D i t + E i t,hD.add hE,fun i t => (h₁ i t).add (h₃ i t),fun i => ?_⟩
  unfold Represents at *
  filter_upwards [h₂ i,h₄ i] with t hd he X p hw hm ha f W hv
  change _ * (D i t f p + E i t f p) = _
  rw [mul_add,hd hw hm ha f W hv,he hw hm ha f W hv,mul_add]

theorem scale (h : Realizes δ F u r a c L) {z : V → ℝ → ℝ} (hz : Across δ z) :
    Realizes δ F u r a c (fun i t p W => z i t * L i t p W) := by
  obtain ⟨D,hD,h₁,h₂⟩ := h
  refine ⟨fun i t => z i t • D i t,hz.smul hD,fun i t => (h₁ i t).smul _,fun i => ?_⟩
  unfold Represents at *
  filter_upwards [h₂ i] with t hd X p hw hm ha f W hv
  change _ * (z i t * D i t f p) = _
  rw [mul_left_comm,hd hw hm ha f W hv,mul_left_comm]

theorem sum {ι : Type} [Fintype ι] {L : ι → V → Reading}
    (h : ∀ j, Realizes δ F u r a c (L j)) :
    Realizes δ F u r a c (fun i t p W => ∑ j, L j i t p W) := by
  unfold Realizes at h
  choose D hD h₁ h₂ using h
  refine ⟨fun i t => ∑ j, D j i t,Across.sum Finset.univ (fun j _ => hD j),
    fun i t => Seam.Law.sum _ fun j _ => h₁ j i t,fun i => ?_⟩
  unfold Represents at *
  filter_upwards [eventually_all.mpr fun j => h₂ j i] with t hd X p hw hm ha f W hv
  change _ * Table.eval p ((∑ j, D j i t) f) = _
  simp only [_root_.sum_apply,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => hd j hw hm ha f W hv

end Realizes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end

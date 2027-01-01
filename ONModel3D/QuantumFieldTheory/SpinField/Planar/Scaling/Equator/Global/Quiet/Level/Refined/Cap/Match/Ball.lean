module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Match.Extend
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Weak
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Positivity

/-! Weak limits of uniformly bounded representing vectors realize
the pointwise limits on paired states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match

open Filter Real Set
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open Quarter (Pairs test)
open Cap.Row (self)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : VonNeumannAlgebra H} {Ω x a z : H} {Y : H →L[ℂ] H} {F : H → ℝ}
    {C k R : ℝ} {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

def Represents (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (F : H → ℝ) (C : ℝ) : Prop :=
  ∃ w : H, ‖w‖ ≤ C ∧ ∀ x a, ‖x‖ = 1 → Pairs u v x a 1 → F x = (⟪w,a⟫_ℂ).re

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

theorem limit {f : ℕ → H → ℝ} (h : ∀ n, Represents u v (f n) C)
    (ht : ∀ x a, ‖x‖ = 1 → Pairs u v x a 1 → Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    Represents u v F C := by
  choose w hw he using h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨z,hz⟩ := Selection.Return.exists_weak_limit U w (.of_forall hw)
  have hm : z ∈ Metric.closedBall (0:H) C :=
    Selection.Return.WeakLimit.mem_closed hz (convex_closedBall ..) Metric.isClosed_closedBall
      (.of_forall fun n => by rw [Metric.mem_closedBall,dist_zero_right]; exact hw n)
  rw [Metric.mem_closedBall,dist_zero_right] at hm
  refine ⟨z,hm,fun x a hx ha => ?_⟩
  have hh := hz (innerSL ℝ a)
  change Tendsto (fun n => ⟪a,w n⟫_ℝ) (U : Filter ℕ) (𝓝 ⟪a,z⟫_ℝ) at hh
  rw [real_inner_comm z a,real_inner_eq_re_inner ℂ] at hh
  refine tendsto_nhds_unique_of_eventuallyEq ((ht x a hx ha).mono_left hu) hh
    (.of_forall fun n => ?_)
  change f n x = ⟪a,w n⟫_ℝ
  rw [real_inner_comm,real_inner_eq_re_inner ℂ]
  exact he n x a hx ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match
end

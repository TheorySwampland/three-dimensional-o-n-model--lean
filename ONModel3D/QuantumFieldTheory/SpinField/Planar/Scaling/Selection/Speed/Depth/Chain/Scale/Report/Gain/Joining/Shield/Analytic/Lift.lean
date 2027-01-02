module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Carrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Complex
import Mathlib.Tactic.Positivity

/-! A bounded complex continuation is fixed on a common disk, while its agreement with a real formula is needed only on the punctured germ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk

open Filter Finset Metric Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Scalar (Hull embed embed_norm)
open Acceleration.Support (Space Fiber)
open scoped Classical Topology

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x y : ℝ → E} {s C K : ℝ}

set_option maxHeartbeats 1000000

def Admits (s C : ℝ) (x : ℝ → E) : Prop :=
  ∃ y : ℂ → Hull E, AnalyticOnNhd ℂ y (ball 0 s) ∧
    (∀ z ∈ ball (0:ℂ) s, ‖y z‖ ≤ C) ∧
      ∀ᶠ t : ℝ in 𝓝[≠] 0, y t = embed _ (x t)

namespace Admits

theorem zero (s : ℝ) : Admits s 0 (fun _ => (0:E)) :=
  ⟨fun _ => 0,fun _ _ => analyticAt_const,fun _ _ => (norm_zero).le,
    .of_forall fun _ => (map_zero _).symm⟩

theorem congr (hx : Admits s C x) (he : x =ᶠ[𝓝[≠] 0] y) : Admits s C y := by
  obtain ⟨f,hf,hb,hr⟩ := hx
  refine ⟨f,hf,hb,?_⟩
  filter_upwards [hr,he] with t ht hh
  rwa [← hh]

theorem mono (hx : Admits s C x) {r B : ℝ} (hr : r ≤ s) (hb : C ≤ B) :
    Admits r B x := by
  obtain ⟨f,hf,h,h₁⟩ := hx
  exact ⟨f,fun z hz => hf z (ball_subset_ball hr hz),
    fun z hz => (h z (ball_subset_ball hr hz)).trans hb,h₁⟩

theorem add (hx : Admits s C x) (hy : Admits s K y) :
    Admits s (C+K) (fun t => x t + y t) := by
  obtain ⟨f,hf,hb,hr⟩ := hx
  obtain ⟨g,hg,hc,hs⟩ := hy
  refine ⟨fun z => f z + g z,fun z h => (hf z h).add (hg z h),
    fun z h => (norm_add_le ..).trans (add_le_add (hb z h) (hc z h)),?_⟩
  filter_upwards [hr,hs] with t ht ht'
  rw [ht,ht',map_add]

theorem linear (hx : Admits s C x) (f : E →L[ℝ] G) (hf : ‖f‖ ≤ 1) :
    Admits s C (fun t => f (x t)) := by
  obtain ⟨g,hg,hb,hr⟩ := hx
  let l := Acceleration.Scalar.extend f
  have hl : ‖l‖ ≤ 1 := (Acceleration.Scalar.extend_norm f).trans hf
  refine ⟨l ∘ g,fun z h => (l.analyticAt _).comp (hg z h),
    fun z h => (l.le_of_opNorm_le hl (g z)).trans ((one_mul _).le.trans (hb z h)),?_⟩
  filter_upwards [hr] with t ht
  rw [Function.comp_apply,ht]
  exact Acceleration.Scalar.extend_embed f _

theorem sum {A : Type} (S : Finset A) {v : A → ℝ → E} {b : A → ℝ}
    (hv : ∀ i ∈ S, Admits s (b i) (v i)) :
    Admits s (∑ i ∈ S, b i) (fun t => ∑ i ∈ S, v i t) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact zero s
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (hv i (mem_insert_self ..)).add (ih fun j hj => hv _ (mem_insert_of_mem hj))

theorem smul (hx : Admits s C x) {a : ℝ → ℝ}
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 s))
    (hb : ∀ z ∈ ball (0:ℂ) s, ‖f z‖ ≤ K)
    (hr : ∀ᶠ t : ℝ in 𝓝[≠] 0, f t = a t) :
    Admits s (K*C) (fun t => a t • x t) := by
  obtain ⟨g,hg,hg',ht⟩ := hx
  refine ⟨fun z => f z • g z,fun z h => (hf z h).smul (hg z h),?_,?_⟩
  · intro z hz
    rw [norm_smul]
    exact mul_le_mul (hb z hz) (hg' z hz) (norm_nonneg _) ((norm_nonneg _).trans (hb z hz))
  filter_upwards [hr,ht] with t h₁ h₂
  rw [h₁,h₂,Complex.coe_smul,map_smul]

end Admits

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk
end

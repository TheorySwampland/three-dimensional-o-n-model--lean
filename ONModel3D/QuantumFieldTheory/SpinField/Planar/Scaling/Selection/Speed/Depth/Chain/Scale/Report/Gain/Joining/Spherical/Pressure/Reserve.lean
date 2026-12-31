module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Activity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Site
import Mathlib.Tactic.Linarith

/-! The same site estimate that pays for the marked clusters also
pays for the unmarked scalar pressure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

variable {I X E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Gas I} {S : Finset I} {a : V → I → ℝ} {A : E → I → ℂ}
    {r B C L : ℝ} {n : ℕ} {g : V →L[ℝ] V}
    {U : I → Finset X} {N : X → Finset X} {d : I → ℕ}

open Translation.Vacuum (Local)

theorem activity_of_local (hr : 0 < r) (hn : 0 < n) (hb : 0 ≤ B)
    (ha : ∀ i ∈ S, ∀ z, ‖z‖ ≤ 5*r → AnalyticAt ℂ (fun y => A y i) z)
    (J : V →L[ℝ] E) (hj : ‖J‖ ≤ 1)
    (he : ∀ x, ‖x‖ ≤ 5*r → A (J x) = fun i => (a x i : ℂ))
    (hg : ∀ x, a (g x) = a x) (hz : a 0 = 0)
    (hc : Cauchy.price r (3/2 * B) ≤ C) (hl : 2*(3/2 * B)/r ≤ L)
    (h : ∀ z, ‖z‖ ≤ 5*r → Local G S U N d B (A z))
    {cells : Finset X} (hv : cells.card ≤ n) (hu : ∀ i ∈ S, ∃ x ∈ cells, x ∈ U i) :
    Activity G S a g J A U r B C L n := by
  have h₀ := h 0 (by rw [norm_zero]; linarith)
  refine ⟨hr,hn,hb,hj,he,hz,hg,ha,⟨cells,1,N,hv,hu,h₀.contact,?_,?_⟩,hc,hl⟩
  · exact fun x => (mul_le_mul_of_nonneg_left (show B ≤ 2*B by linarith)
      (Nat.cast_nonneg _)).trans (h₀.capacity x)
  intro z hZ x
  refine le_trans ?_ ((h z hZ).charge x)
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have hm : ((U i).card : ℝ) ≤ d i := by exact_mod_cast h₀.size i (mem_filter.mp hi).1
  linarith [Nat.cast_nonneg (α := ℝ) (d i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end

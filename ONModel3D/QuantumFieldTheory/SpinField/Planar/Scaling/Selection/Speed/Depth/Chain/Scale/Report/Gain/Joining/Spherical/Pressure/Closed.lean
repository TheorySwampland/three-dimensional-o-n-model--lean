module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Last

/-! The same scalar differentiation theorem now applies at the
coarsest level. No terminal transfer operator is needed. -/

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

namespace Terminal

variable {Z : V → ℝ} {f : E → ℂ} {J : V →L[ℝ] E}


theorem Control.transfer (h : Control f J Z g r B C L n)
    {x : V} (hx : ‖x‖ ≤ r) :
    ∃ D, Transfer x g (.id ℝ ℝ) (fun y => Real.log (Z y) / n) D r C L := by
  have hs (z : E) (hz : ‖z‖ ≤ 5*r) :
      ∃ w, one.Small (fun _ => f z-1) w {()} ∧ ∑ i ∈ ({()} : Finset Unit), w i ≤ n*B :=
    ⟨_,small (h.near z hz),by rw [sum_singleton]; exact h.volume⟩
  have ht := scalar (A := fun z _ => f z-1) (a := fun y _ => Z y-1)
    h.radius h.count h.nonneg hs (fun _ _ z hz => (h.analytic z hz).sub analyticAt_const)
    J h.contract (fun y hy => by simp [h.real y hy])
    (g := g) (fun y => by simp [h.even]) (by ext; simp [h.zero]) h.smooth h.tangent hx
  simpa only [Gas.pressure,partition] using ht

end Terminal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end

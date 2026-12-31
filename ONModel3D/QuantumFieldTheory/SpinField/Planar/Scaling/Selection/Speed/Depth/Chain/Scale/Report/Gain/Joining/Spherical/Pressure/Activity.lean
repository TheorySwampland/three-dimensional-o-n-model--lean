module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rooted activity estimates give the same derivative bounds for
every level, including the coarsest one. The normalization counts
cells and can be larger than the exact number of cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

variable {I E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Gas I} {s : Finset I} {a : V → I → ℝ} {A : E → I → ℂ}
    {r B C L : ℝ} {n : ℕ} {g : V →L[ℝ] V}

variable {X : Type*}

structure Activity (G : Gas I) (s : Finset I) (a : V → I → ℝ)
    (g : V →L[ℝ] V) (J : V →L[ℝ] E) (A : E → I → ℂ)
    (U : I → Finset X) (r B C L : ℝ) (n : ℕ) : Prop where
  radius : 0 < r
  count : 0 < n
  nonneg : 0 ≤ B
  contract : ‖J‖ ≤ 1
  real : ∀ x, ‖x‖ ≤ 5*r → A (J x) = fun i => (a x i : ℂ)
  zero : a 0 = 0
  even : ∀ x, a (g x) = a x
  analytic : ∀ i ∈ s, ∀ z, ‖z‖ ≤ 5*r → AnalyticAt ℂ (fun y => A y i) z
  root : ∃ (cells : Finset X) (α : ℝ) (R : X → Finset X), cells.card ≤ n ∧
    (∀ i ∈ s, ∃ x ∈ cells, x ∈ U i) ∧
    (∀ i ∈ s, ∀ j ∈ s, G.clash i j → ∃ x ∈ U i, ∃ y ∈ R x, y ∈ U j) ∧
    (∀ x, (R x).card * B ≤ α) ∧
    ∀ z, ‖z‖ ≤ 5*r → ∀ x, ∑ i ∈ s with x ∈ U i, Gas.weighted U (A z) α i ≤ B
  smooth : Cauchy.price r (3/2*B) ≤ C
  tangent : 2*(3/2*B)/r ≤ L

namespace Activity

variable {J : V →L[ℝ] E} {U : I → Finset X}
    (h : Activity G s a g J A U r B C L n)
include h

theorem small (z : E) (hz : ‖z‖ ≤ 5*r) :
    ∃ w, G.Small (A z) w s ∧ ∑ i ∈ s, w i ≤ n*B := by
  obtain ⟨cells,α,R,hc,ha,hi,hn,hw⟩ := h.root
  exact ⟨_,Gas.rooted U R hi hn (hw z hz),
    (Gas.volume (Gas.weight_nonneg _ _ _) s cells U ha (fun x _ => hw z hz x)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) h.nonneg)⟩

theorem real_small {v : V} (hv : ‖v‖ ≤ r+r) : ∃ w, G.Small (a v) w s := by
  have hv' : ‖v‖ ≤ 5*r := by linarith [h.radius]
  obtain ⟨w,hw,_⟩ := h.small (J v) ((Cauchy.apply_le J h.contract v).trans hv')
  exact ⟨w,hw.mono (fun i _ => by rw [h.real v hv']; simp)⟩

theorem transfer {x : V} (hx : ‖x‖ ≤ r) :
    ∃ D, Transfer x g (.id ℝ ℝ) (fun y => G.pressure (a y) s / n) D r C L :=
  scalar h.radius h.count h.nonneg h.small h.analytic J h.contract h.real h.even h.zero
    h.smooth h.tangent hx

end Activity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end

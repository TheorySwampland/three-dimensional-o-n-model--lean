module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cone
import Mathlib.Tactic.Ring

/-! Compare solutions with different terminal laws or different
continuations of the data above level m. Their microscopic tilts
agree up to twice the iteration tail at depth m. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C b D γ r a : ℝ} {M : ℕ}

variable {d : Data E U} {init : U → E} {step : ℕ → E → E} {mask : ℕ → Bool}
    {x y z : State E U} {ρ θ ε δ : ℝ}

variable {d' : Data E U} {init' : U → E} {step' : ℕ → E → E} {mask' : ℕ → Bool}
    {m n : ℕ}

namespace Match

variable (h : Match m d d' init init' step step' mask mask')
include h

theorem tilt (hx : Solution d init step mask ρ θ a x)
    (hy : Solution d' init' step' mask' ρ θ a y) :
    ‖x.v - y.v‖ ≤ 2*a/2^m := by
  have he := (h.iter (n := 0) m (by omega)).start
  have h1 := (hx.error m).symm.start
  rw [he] at h1
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h1 (hy.error m).start).trans_eq (by ring))

local notation "σ" => slack b D γ
local notation "τ" => rate b D γ

theorem activity (hs : Budget M C b D γ) (hd : d.Bounds C b D γ) (hd' : d'.Bounds C b D γ)
    (hx : Solution d init step mask σ τ a x) (hy : Solution d' init' step' mask' σ τ a y)
    {j : ℕ} (hj : j ≤ m) :
    ‖d.field x j - d'.field y j‖ ≤ 4*a*τ^j/2^(m-j) := by
  have he := h.field (h.iter (n := j) (m-j) (by omega)) hj le_rfl
  have h1 := field_close hs hd (hx.error (m-j)).symm j
  rw [he] at h1
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h1 (field_close hs hd' (hy.error (m-j)) j)).trans_eq (by ring))

end Match

theorem Solution.stopped (hx : Solution d init step (stop m) ρ θ a x) :
    d.field x 0 = init x.v ∧ (∀ j < m, d.field x (j+1) = step j (d.field x j)) ∧
      d.Q m (d.field x m) = 0 :=
  ⟨d.initial _ _ _ _ hx.fixed,fun j hj => d.layer _ _ _ _ hx.fixed (decide_eq_true hj),
    d.terminal _ _ _ _ hx.fixed (by simp [stop])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end

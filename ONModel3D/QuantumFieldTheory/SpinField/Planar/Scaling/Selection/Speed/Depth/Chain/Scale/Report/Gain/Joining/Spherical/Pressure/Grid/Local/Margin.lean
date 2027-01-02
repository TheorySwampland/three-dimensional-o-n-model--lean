module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Take the final microscopic accuracy after the target radius and
right-inverse tolerance have already been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local

open Finset Reference Atlas Pressure.Geometry
open Spherical.Projection (Canvas height rate)
open Real (exp)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {ξ₀ τ r B R C : ℝ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

local notation "V" => Body n ha W
local notation "X" => (Cell n → U)
local notation "read" => Record.coordinate (ha := ha) (G := W)
local notation "S" => active n A ha


variable {f : (Cell n → U) → Body n ha W}

open Filter
open scoped Topology

variable {K s e δ : ℝ}

namespace Budget

variable (h : Budget ha ξ₀ K R C) (hn : 0 < n) (p : Triple f) (hf : Pieces f)

include h in
theorem choose (hs : 0 < s) (he : 0 < e) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ R ∧ δ ≤ s ∧
      (price ξ₀ K*(δ+δ))^2 ≤ e ∧ C*δ ≤ e/2 := by
  have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ := ((ht.add ht).const_mul (price ξ₀ K)).pow 2
  have h₂ := ht.const_mul C
  rw [add_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)] at h₁
  rw [mul_zero] at h₂
  filter_upwards [self_mem_nhdsWithin,ht.eventually_le_const h.radius,
    ht.eventually_le_const hs,h₁.eventually_le_const he,h₂.eventually_le_const (half_pos he)]
    with δ hδ hr hs h₁ h₂
  exact ⟨hδ,hr,hs,h₁,h₂⟩

include h hn

omit [NormedSpace ℝ U] in
theorem origin (hr : 0 < δ) (hs : δ ≤ R) (hu : Paid f K (δ+δ))
    (he : (price ξ₀ K*(δ+δ))^2 ≤ e) : ‖f 0‖ ≤ e :=
  ((h.reduced hr hs hu).norm h.sum hn (sq_nonneg _)
    (by rw [norm_zero]; positivity)).trans he

include hf in
theorem initial (hr : 0 < δ) (hs : δ ≤ R) (hu : Paid f K (δ+δ))
    (he : C*δ ≤ e/2) : ‖p.D 0‖ ≤ e/2 :=
  (h.derivative hn p hf hr hs hu (by rw [norm_zero]; exact hr.le)).trans he

end Budget

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fitted

/-! The microscopic chart gives the actual polynomial response on
the doubled ball. The affine perturbation is measured before the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical
open Critical
variable {I X : Type} [Fintype I] [MetricSpace X] {a : Schedule} {R : Mesh I X}
    {d τ : ℝ} {N : ℕ} {Q : FieldLaw 2} {M : SpinTest 2 → ℝ}
    {p : Seminorm ℝ (SpinTest 2)}

open Reference.Intermediate (stop)
variable {P : Prefix a} {W : ℕ → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Tower W N a.r P.C a.L}
    {b : F} {B : ∀ i, W i} {K C H δ A : ℝ}

structure Micro (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Tower W N a.r P.C a.L) {n : ℕ} (G : Observation.Grid n I) (Q : FieldLaw 2) where
  U : F → W 0
  D : F → F →L[ℝ] W 0
  sign : F →L[ℝ] F
  read : F →ₗ[ℝ] (Fin n → I → ℝ)
  regular : Regular U D a.r P.C
  parity : ∀ x, ‖x‖ ≤ a.r+a.r → w.sign 0 (U x) = U (sign x)
  polynomial : ∀ x, ‖x‖ ≤ a.r+a.r → w.Z 0 (U x) = G.polynomial Q (read x)

namespace Micro

variable {n : ℕ} {G : Observation.Grid n I} (h : Micro F w G Q)

theorem parity_near (hb : ‖b‖ ≤ a.r) :
    (w.sign 0 ∘ h.U) =ᶠ[𝓝 b] (h.U ∘ h.sign) := by
  filter_upwards [continuous_norm.continuousAt.eventually_le_const
    (hb.trans_lt (lt_add_of_pos_right _ P.radius))] with x hx
  exact h.parity x hx

theorem observed {link : Fin n → Fin n → I → Field 2} {c : F} {f : SpinTest 2} (hb : ‖b‖ ≤ a.r) (hc : ‖c‖ ≤ a.r)
    (hl : ∀ i j, h.read c i j = (∑ k, link i k j) f) :
    w.Z 0 (h.U (b+c)) = tiltAt G Q (h.read b) link f ∧
    w.Z 0 (h.U b) = G.polynomial Q (h.read b) := by
  rw [h.polynomial _ ((norm_add_le _ _).trans (add_le_add hb hc)),
    h.polynomial _ (hb.trans (le_add_of_nonneg_right P.radius.le)),map_add]
  have hi : h.read c = fun i j => (∑ k, link i k j) f := funext fun i => funext (hl i)
  rw [hi]
  exact ⟨rfl,rfl⟩

end Micro

structure Tuned {n : ℕ} {G : Observation.Grid n I} (h : Micro F w G Q) (b : F) (B : ∀ i, W i) : Prop where
  fixed : h.sign b = b
  size : ‖b‖ ≤ a.r
  initial : h.U b = B 0
  layer : ∀ i < N, B (i+1) = w.T i (B i)
  bound : ∀ i ≤ N, ‖B i‖ ≤ a.r ∧ P.C*‖B i‖ ≤ 1 ∧ ‖B i‖ ≤ P.C * (a.ρ^2)^i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end

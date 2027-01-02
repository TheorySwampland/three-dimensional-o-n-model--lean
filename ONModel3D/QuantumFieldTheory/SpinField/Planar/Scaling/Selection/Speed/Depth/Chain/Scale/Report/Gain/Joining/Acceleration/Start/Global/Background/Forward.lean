module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Coefficient

/-! The terminal Taylor coefficient is paid once by the initial observation and the excess graph cost. The integer bound on the cloud need only enter the derivative estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology

variable {κ I Z α : Type} [Fintype α] {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
    (q : α → Atlas.Space) (d : α → ℝ)

local notation "W" => Surface.State I Z M m

variable {q d} {K : Kernel I Z M m} {T : Reading I Z M m} {A : ℝ}

theorem Scaled.cost (hs : Scaled q d η θ T) (hd : ∀ i, 0 < d i)
    (hA : 0 ≤ A) (ht : ∀ x, |T η 0 x| ≤ A) {a : Wide}
    (ha : η.val ≤ a.val) (ha' : a.val ≤ θ.val) :
    ‖T a 0‖ ≤ A := by
  refine (Table.norm_le hA).mpr fun x => ?_
  rw [Real.norm_eq_abs]
  have h₁ := congrArg abs (hs η a le_rfl ha ha' 0 x)
  rw [abs_mul,abs_of_pos (price_pos ..),abs_mul,abs_of_pos (price_pos ..)] at h₁
  apply le_of_mul_le_mul_left _ (price_pos M q d (1/(m:ℝ)) a x.2.val)
  rw [← h₁]
  exact mul_le_mul (mono q d hd ha M _ _) (ht x) (abs_nonneg _) (price_pos ..).le

namespace Bound

variable (h : Bound q d η θ h₀ B K) (hd : ∀ i, 0 < d i)

include h hd in
theorem forward (hs : Scaled q d η θ T) (hv : Velocity η θ K T) (hA : 0 ≤ A)
    (ht : ∀ x, |T η 0 x| ≤ A) (x : N W) (hn : h₀ ≤ n) (k : ℕ) :
    |N.eval _ x (T θ k)| ≤ A * ‖x‖ * coefficient (4 * Start.factor B (θ.val-η.val)) n k := by
  have hr : (h.operation hd (n+k)).Paired k (h.evaluate T (n+k)) := by
    have hh := h.paired hd hs hv (n+k)
    exact ⟨fun j hj => hh.relax j (by omega),fun j hj => hh.insert j (by omega)⟩
  let cut : ℕ → Submodule ℝ (N W) := fun _ => ⊤
  have hl : (h.operation hd (n+k)).Local cut :=
    ⟨fun _ _ _ _ => by simp [cut],fun _ _ _ _ _ => by simp [cut]⟩
  have hm : ∀ y ∈ cut (0+k), |h.evaluate T (n+k) k 0 y| ≤ A * ‖y‖ := by
    intro y _
    rw [← Real.norm_eq_abs,mul_comm A ‖y‖]
    exact (N.norm_pair y (T (Start.width h.room (max (n+k) h₀) k) 0)).trans (mul_le_mul_of_nonneg_left
      (hs.cost hd hA ht (width_lower h.room _ _) (width_upper h.room _ _)) (norm_nonneg _))
  have hu := Activation.price hr (h.expense hd (n := n+k) (by omega)) hl x
    (l := 0) (by simp [cut]) hA hm
  have he : h.evaluate T (n+k) 0 k x = N.eval _ x (T θ k) := by
    change N.eval _ x (T (Start.width h.room (max (n+k) h₀) 0) k) = _
    rw [width_zero]
  rwa [he] at hu

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background
end

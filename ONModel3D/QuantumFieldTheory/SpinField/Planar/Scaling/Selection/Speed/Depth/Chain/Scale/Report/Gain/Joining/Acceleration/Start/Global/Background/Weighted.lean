module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background.Forward

/-! Each active site costs a factor at the base of the recursion. A derivative of order k can add at most k sites, so only the growth rate changes for the newly active sites. -/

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

variable {q d} {K : Kernel I Z M m} {T : Reading I Z M m} {A u : ℝ}

theorem Scaled.cost_at (hs : Scaled q d η θ T) (hd : ∀ i, 0 < d i)
    {x : W} (ht : |T η 0 x| ≤ A) {a : Wide}
    (ha : η.val ≤ a.val) (ha' : a.val ≤ θ.val) :
    |T a 0 x| ≤ A := by
  have he := congrArg abs (hs η a le_rfl ha ha' 0 x)
  rw [abs_mul,abs_of_pos (price_pos ..),abs_mul,abs_of_pos (price_pos ..)] at he
  apply le_of_mul_le_mul_left _ (price_pos M q d (1/(m:ℝ)) a x.2.val)
  rw [← he]
  exact mul_le_mul (mono q d hd ha M _ _) ht (abs_nonneg _) (price_pos ..).le

namespace Bound

private theorem grade_rate (C u A L : ℝ) (l n k : ℕ) :
    A*u^(l+k)*L * coefficient C n k = A*u^l*L * coefficient (C*u) n k := by
  rw [pow_add,coefficient,coefficient,mul_right_comm C u ((n:ℝ)+k),
    mul_pow (C * ((n:ℝ)+k)) u,← mul_div_assoc,← mul_div_assoc]
  ac_rfl

variable (h : Bound q d η θ h₀ B K) (hd : ∀ i, 0 < d i) {l : ℕ}

include h hd in
theorem forward_at (hs : Scaled q d η θ T) (hv : Velocity η θ K T)
    (hA : 0 ≤ A) (hk : 1 ≤ u)
    (hstep : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i w,
      K a i w ∈ Activation.grade (fun x : W => x.1.seen.card) (w.1.seen.card+1))
    (ht : ∀ x, |T η 0 x| ≤ A*u^x.1.seen.card)
    (x : N W) (hx : x ∈ Activation.grade (fun x : W => x.1.seen.card) l) (hn : h₀ ≤ n) (k : ℕ) :
    |N.eval _ x (T θ k)| ≤ A*u^l * ‖x‖ *
      coefficient (4 * Start.factor B (θ.val-η.val) * u) n k := by
  have hr : (h.operation hd (n+k)).Paired k (h.evaluate T (n+k)) := by
    have hh := h.paired hd hs hv (n+k)
    exact ⟨fun j hj => hh.relax j (by omega),fun j hj => hh.insert j (by omega)⟩
  have hl := h.operation_local hd (fun x : W => x.1.seen.card) hstep (n+k)
  have h₀' := mul_nonneg hA (pow_nonneg (zero_le_one.trans hk) (l+k))
  have hm : ∀ y ∈ Activation.grade (fun x : W => x.1.seen.card) (l+k),
      |h.evaluate T (n+k) k 0 y| ≤ A*u^(l+k) * ‖y‖ := by
    intro y hy
    change |N.eval _ y (T (Start.width h.room (max (n+k) h₀) k) 0)| ≤ _
    refine Activation.graded hy h₀' ?_
    intro w hw
    exact (hs.cost_at hd (ht w) (width_lower ..) (width_upper ..)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk hw) hA)
  have hu := Activation.price hr (h.expense hd (n := n+k) (by omega)) hl x hx h₀' hm
  have he : h.evaluate T (n+k) 0 k x = N.eval _ x (T θ k) := by
    change N.eval _ x (T (Start.width h.room (max (n+k) h₀) 0) k) = _
    rw [width_zero]
  rwa [he,grade_rate] at hu

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background
end

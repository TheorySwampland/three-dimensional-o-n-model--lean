module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Assembly
import Mathlib.Tactic.Positivity

/-! Pay one constant for every fixed operator, before choosing
the block exponent. The residual error and the perturbation of
the triangular average are the only restrictions left on depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Network.Flow Network.Flow.Slot Calibration.High

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (m : Panel h p H U)

local notation "E" => Mass F u

def expense (K C : ℝ) (k : ℕ) : ℝ :=
  max (max (max 1 ‖m.Q‖) (max ‖m.S‖ K)) (max
    (max (K * (1+‖packet m‖)) (2*total k (loss m K))) (max C (K*m.gain)))

omit [CompleteSpace H] in
theorem expense_one (K C : ℝ) (k : ℕ) : 1 ≤ expense m K C k :=
  ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)

namespace Child

variable {m} {I : Type} [Fintype I] {b K C D d : ℝ} {k n : ℕ} {L : U ≃L[ℝ] U}
    (w : Child m I b K k)

theorem calibrated (hK : 0 ≤ K) (hC : 0 ≤ C) (hb : 0 < b)
    (hr : ((m.a*γ)⁻¹)^n = (b^d)⁻¹) (hd : (m.α * (m.a*γ))^n ≤ b^D)
    (hm : ∀ x, m.i (L x) = (m.t^n) (m.i x))
    (hL : ∀ x, ‖L.symm x‖ ≤ C*(m.α * (m.a*γ))^n * ‖x‖)
    (he : error m C n ≤ 1) (hs : perturb m K C n * total k (loss m K) ≤ 1/2) :
    ∃ a : ArrayData I E U (expense m K C k) b D d, a.J = w.J ∧
      (∀ j, a.Q j = m.Q) ∧ (∀ j, a.S j = m.S) ∧ (∀ j, a.A j = w.step n) := by
  let _ : FiniteDimensional ℝ U := m.finite
  let _ : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  have ht : 0 ≤ perturb m K C n := by
    have hg : 0 ≤ m.gain := norm_nonneg _
    have hα := m.split.back.1
    unfold perturb error
    positivity
  obtain ⟨W,hw,hw'⟩ := average hb w.count m.Q (fun i => (w.move i).comp (packet m))
    w.flag w.first w.last w.triangular (show 0 ≤ loss m K by unfold loss; positivity)
      w.packet_le (w.image n L) ht hs (w.project_le hK hL)
  let M := expense m K C k
  have hmax : expense m K C k ≤ M := le_rfl
  unfold expense at hmax
  simp only [max_le_iff] at hmax
  rcases hmax with ⟨⟨⟨_,hQ⟩,hS,hJ⟩,⟨hT,hW⟩,hB,hA⟩
  let row : Row I M b D m.Q m.S (w.step n) :=
    ⟨w.count,w.image n L,L,W,fun i => (w.image_le hK hL he i).trans hT,hw'.trans hW,
      fun x => (hL x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hB hd (pow_nonneg (mul_nonneg m.split.back.1
          (mul_pos m.positive h.radius).le) _) (hC.trans hB)) (norm_nonneg _)),
      w.step_low hm,hw⟩
  have hu (x : E) (hx : m.Q x = 0) : ∃ f : I → E, w.step n x = ∑ i, f i ∧
      ∀ i, ‖f i‖ ≤ M*(b^d)⁻¹*‖x‖ := by
    refine ⟨fun i => w.move i (m.lift n x),w.step_apply n x,fun i => ?_⟩
    have h₁ := (w.move_le i _).trans (mul_le_mul_of_nonneg_left (m.high n x hx) hK)
    rw [hr,← mul_assoc,← mul_assoc] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA (by positivity)) (norm_nonneg _))
  exact ⟨⟨fun _ => m.Q,fun _ => m.S,fun _ => w.step n,w.J,
      fun _ => hQ,fun _ => hS,w.base.trans hJ,fun _ => m.project_S,
      w.menu,fun _ => row,fun _ => hu⟩,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

end Child

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end

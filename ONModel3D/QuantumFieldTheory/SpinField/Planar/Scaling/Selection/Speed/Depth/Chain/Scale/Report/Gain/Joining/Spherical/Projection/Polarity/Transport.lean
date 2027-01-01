module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Identify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Changing the sign of a causal input commutes with every finite renewal. The low coordinate is then fixed by uniqueness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow Network.Flow.Slot Calibration.High
open Filter Acceleration
open scoped Topology

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (m : Panel h p H L)

local notation "E" => Mass F u
local notation "τ" => (m.a*γ)

open Projection.Stream (coordinate correction excess estimate feed)

variable (J : Mass F u →L[ℝ] Mass F u) (P : Module.End ℝ (κ → ℝ))
    (ha : ∀ n (x : Mass F u), J (h.advance n x) = h.advance n (J x))
    (hd : ∀ y, J (p.column η (m.D y)) = p.column η (m.D (P y)))
    (hr : ∀ x, P (m.r x) = m.r (J x))
    (b c : Line (κ → ℝ)) (hc : ∀ n, c n = P (b n))

include ha hd hr hc

set_option maxHeartbeats 600000 in
omit [CompleteSpace H] in
theorem transport (x : E) (n : ℕ) : J (m.lift n x + correction m n b) =
    m.lift n (J x) + correction m n c := by
  let A (j : ℕ) := m.a • h.advance j
  have he (j : ℕ) (y : E) : J (A j y) = A j (J y) := by
    rw [show A j = m.a • h.advance j from rfl,_root_.smul_apply,map_smul,ha,_root_.smul_apply]
  rw [Panel.lift,raw,correction,_root_.smul_apply,_root_.smul_apply,_root_.smul_apply,
    _root_.smul_apply,← smul_add,← smul_add,map_smul]
  congr 1
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp only [renewal,feed,_root_.zero_apply,add_zero]; rfl
    | succ n =>
      rw [Stream.step,Stream.step,map_add,map_sum,he]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
      rw [he,hd,map_add,hr,ih (n-j) (by omega),hc]

theorem exchange (hf : Shift.FiniteRead m) (R : L →L[ℝ] L)
    (hq : ∀ x : Mass F u, m.Q (J x) = R (m.Q x))
    (hb : ∀ j ≤ (0:ℤ), b j = 0) :
    coordinate m c = R (coordinate m b) := by
  let x := -m.S (coordinate m b)
  have hx : m.Q x + coordinate m b = 0 := by unfold x; rw [map_neg,m.project_S,neg_add_cancel]
  have hz : ∀ j ≤ (0:ℤ), c j = 0 := fun j hj => by rw [hc,hb j hj,map_zero]
  have ht := identify m hf (J x) c hz (‖J‖ * (m.gain*‖x‖ + ‖excess m‖*‖b‖)) (by
    intro n
    rw [← transport m J P ha hd hr b c hc,mul_left_comm]
    exact J.le_opNorm_of_le (estimate m n x b hb hx))
  unfold x at ht
  rw [hq,map_neg,m.project_S,map_neg,neg_add_eq_zero] at ht
  exact ht.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end

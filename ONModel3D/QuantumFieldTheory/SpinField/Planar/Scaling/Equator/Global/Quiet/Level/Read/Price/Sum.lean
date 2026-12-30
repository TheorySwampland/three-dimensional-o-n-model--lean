module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Event.Measurement
import UniqueCFT.Conformal.WordVacuum
import Mathlib.Tactic.Positivity

/-! Sum the charges of the omitted disks in a homogeneous
state. The operator on the remote region is in every frame's
commutant. Its success probability cancels individually in
the comparison with the vacuum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut.View

open Set Metric Strong.Opening Mix
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {N A B : Set ℂ} {c : ℂ} {d b s t C : ℝ} {k : ℕ} {g : Chart N c d b k}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {Y : H →L[ℂ] H} {F : VonNeumannAlgebra H}
    (u : View g s t)

local notation "M" => planeNet G.net

variable [TopologicalSpace.SeparableSpace H]

theorem fill (m : Seamless M) (v : Vacuum x)
    (hA : IsOpen A) (ha : A ⊆ closedBall c (d/4)) (he : Disjoint N A)
    (l : Finset ↥g.cross.points) :
    chargeAt x (M u.rest) (M (Frames.displayed u.rest u.piece l)) (M A) ≤
      ∑ i ∈ l, frameCharge x M u.rest (u.window i) (u.piece i) := by
  classical
  have p := u.frames m ha
  have hd : Disjoint u.rest A :=
    (g.separate u.inward.le ha he).symm.mono_left sdiff_subset
  have hp := open_matrix m.planar (planeNet_openLimit G.net) hA
  induction l using Finset.induction_on with
  | empty => simp [Frames.displayed,chargeAt_self]
  | @insert i l hi ih =>
    let R := Frames.displayed u.rest u.piece l
    have ho : IsOpen R := p.opened_display u.opened l
    have hr := m.planar.locality (p.disjoint_display hd l)
    have hs := m.planar.locality (p.disjoint_display hd (insert i l))
    have hu : Frames.displayed u.rest u.piece (insert i l) = R ∪ u.piece i := by
      ext z
      simp [R,Frames.displayed,or_left_comm,or_comm]
    have h₁ : M u.rest ≤ M R := m.planar.isotone subset_union_left
    have h₂ : M R ≤ M (Frames.displayed u.rest u.piece (insert i l)) := by
      rw [hu]
      exact m.planar.isotone subset_union_left
    have hn : M (u.rest ∩ u.window i) ≤ M R :=
      (m.planar.isotone inter_subset_left).trans h₁
    rw [chain v hp h₁ h₂ hs,hu,union_net m ho (p.read i),Finset.sum_insert hi,
      add_comm (frameCharge ..)]
    exact add_le_add ih (endpoint v hp
      (open_matrix m.planar (planeNet_openLimit G.net) (p.read i)) hr hn
      (p.remote_display m u.opened hi) (u.apart m i))

theorem gain_cost (m : Seamless M) (hΩ : ‖G.vacuum‖ = 1)
    (hA : IsOpen A) (ha : A ⊆ closedBall c (d/4)) (he : Disjoint N A)
    (hb : ball c (2*d) ⊆ B) (hC : 0 ≤ C)
    (hc : ∀ i, frameCharge G.vacuum M u.rest (u.window i) (u.piece i) ≤ ENNReal.ofReal C)
    (hf : Factor F) (hF : F ≤ M A) (hY : Y ∈ (M B).commutant) :
    gain F (M u.rest) (M (pool N c d s)) (Y G.vacuum) ≤ (k:ℝ) * (‖Y‖^2 * C) := by
  by_cases hx : Y G.vacuum = 0
  · rw [hx,gain_zero]
    positivity
  have hw := u.fill m (UniqueCFT.Entropy.PulseWord.Algebra.vacuum (norm_direction hx)) hA ha he Finset.univ
  rw [u.displayed m] at hw
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (k:ℝ) * (‖Y‖^2*C))).mp
  rw [Mix.gain,Mix.value,Mix.value,← mul_sub,ENNReal.ofReal_mul (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((change_le hf hF _ _ _).trans hw) zero_le).trans ?_
  rw [Finset.mul_sum]
  have h₁ (i : ↥g.cross.points) : Y ∈ (M (u.window i)).commutant := by
    have hd : d ≤ 2*d := (le_add_of_nonneg_right g.size.le).trans_eq (two_mul d).symm
    have hi := (u.inner i).trans ((ball_subset_ball hd).trans hb)
    exact anti (m.planar.isotone hi) hY
  refine le_trans (b := ∑ _i : ↥g.cross.points, ENNReal.ofReal (‖Y‖^2*C))
    (Finset.sum_le_sum fun i _ => ?_) ?_
  · have hy := anti (m.planar.isotone (show u.rest ∩ u.window i ⊆ u.window i from
      inter_subset_right)) (h₁ i)
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    exact (Event.charge_le hΩ hy (le_join_right _ _ (h₁ i))
      (le_join_left _ _) (u.apart m i)).trans (mul_le_mul_of_nonneg_left (hc i) zero_le)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g.count) zero_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut.View

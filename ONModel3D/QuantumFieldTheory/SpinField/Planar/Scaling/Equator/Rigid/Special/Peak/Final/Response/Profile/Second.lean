module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Identify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each magnetic coordinate differentiates once or more. Its input is
the measured drift divided by the common lattice amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain gain_pos)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Response (Family)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v K D α U A B C L M t s ρ : ℝ} {x y z c : Point 2}
    {Ω f g : Point 2 → ℝ} {n m j : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable {W : Point 2 → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → Point 2 → ℝ} {r : E}

variable {V : ℝ} {hν : IsFreeBoundaryState betaChi F.ν}



def Drift (F : Frame) (w : Window) (a : ℝ) (Ω : Point 2 → ℝ) (m : ℕ) (V : ℝ) :=
  ∀ y, ‖y‖ ≤ 4*w.L → ∀ j, 0 < j → j ≤ m →
    |iteratedDeriv j (gap F a (Ω y)) (Ω y)| ≤ V * depth y^(1/16:ℝ)

theorem second (hν : IsFreeBoundaryState betaChi F.ν) (hq : Family q)
    (he : 1 ≤ w.L) (h : Jet (shrink w w.L) q r m D) (hD : 1 ≤ D)
    (hd : Drift F w a (q r) m V) (hj : 0 < j) (hm : j ≤ m)
    (v : Fin j → E) (hv : ∀ i, ‖v i‖ ≤ 1) (y : Disc w) :
    |(iteratedFDeriv ℝ j (arrow hν w a hq r) r v).2 y| ≤
      orderPrice j * ((2*D)^m * V) * depth y.val^(1/16:ℝ) := by
  have hy : ‖y.val‖ ≤ 4*w.L := by
    have hy' : ‖y.val‖ ≤ extent w := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using y.property
    exact hy'.trans (max_le (by linarith) le_rfl)
  rw [proj_second,scalar_chain (hq.single _) (gap_smooth hν _ _)]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [orderPrice,← Finset.card_univ,mul_assoc,← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun s _ => ?_
  have hp := (h.product hD hm v hv s).value y.val hy
  rw [mul_one] at hp
  rw [abs_mul,mul_assoc]
  exact mul_le_mul hp (hd _ hy _ (s.length_pos hj) (s.length_le.trans hm))
    (abs_nonneg _) ((abs_nonneg _).trans hp)

theorem first_field (hν : IsFreeBoundaryState betaChi F.ν) (h : Height w c U (q r))
    (ho : Optics.Constants F.ν K) (ha : Rated F (m+1) A) (hq : Family q)
    (hd : Jet w q r m D) (hD : 1 ≤ D) (hf : 1 ≤ w.f) (he : w.f ≤ w.L)
    (hj : j ≤ m) (v : Fin j → E) (hv : ∀ i, ‖v i‖ ≤ 1) (a : ℝ) :
    let X := input w (iteratedFDeriv ℝ j (arrow hν w a hq r) r v)
    (∀ y, |X y| ≤ charge m j D A K U * decay (y-c)) ∧
      ∀ y z, dist z y ≤ 1 → |X z - X y| ≤
        gatePrice K (charge m j D A K U) * decay (y-c) * dist z y^(1/8:ℝ) := by
  intro X
  have H := (primary h ho ha hq hd hD hj v hv).gate ho hf
    (fun y => (decay_pos (y-c)).le)
    (fun y z hz => Chart.decay_transfer (by rw [dist_comm]; linarith only [hz]) c)
  dsimp only [X]
  simp_rw [arrow_field hν a hq r v (zero_lt_one.trans_le hf) he]
  exact H

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end

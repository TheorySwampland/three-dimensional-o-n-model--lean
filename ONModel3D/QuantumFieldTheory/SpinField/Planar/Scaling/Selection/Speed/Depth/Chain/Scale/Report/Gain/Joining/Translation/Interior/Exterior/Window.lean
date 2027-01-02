module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Clearance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A centered shell at distance proportional to the radius of the test window encloses every admissible graph on every subcollection of cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Network Network.Flow Filter MeasureTheory
open Network.Flow.Room (Enclosure octave_bounds)
open Network.Volume (Space)
open Acceleration.Start.Local (region region_measurable)
open Acceleration.Support (Fiber)
open Shield.Frontier.Letter.Activation.Record
open QFTInfra.Foundation (Point)
open scoped Classical Topology

variable {κ J : Type} [CommRing J] [Algebra ℝ J] {F G : Frame κ}
    {R X : Finset Site} {r c : ℝ} {m n : ℕ} {I : Flow.Family → Point 2 → J}
    {μ : Module.Dual ℝ J}

set_option maxHeartbeats 1100000

def reachFactor (F : Frame κ) (r : ℝ) : ℝ := (2+3*r*F.protect)*F.period

theorem reach_pos (hf : 0 < F.protect) (hr : 0 < r) : 0 < reachFactor F r :=
  mul_pos (add_pos two_pos (mul_pos (mul_pos (by norm_num) hr) hf)) F.period_pos

theorem sparse_shell (hf : 0 < F.protect) (hp : G.period = F.period) (hl : G.long = F.long)
    (he : G.protect = F.protect) (hr : 0 < r) (hm : 1 ≤ m) :
    ∃ q : Flow.Sphere, q.1 = 0 ∧ 2 ≤ q.2.val ∧ q.2.val ≤ reachFactor F r * m ∧
      ∀ R ⊆ box m, ∀ w : Fiber G (r/2) r R, Enclosure F w.val q := by
  let L : ℝ := (2+3*r*F.protect)*m
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₀ : 2 ≤ L := le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ 3*r*F.protect))
    (le_mul_of_one_le_right (by positivity) hm')
  have hL : 0 < L := two_pos.trans_le h₀
  obtain ⟨ha,hb⟩ := octave_bounds F hL
  let q : Flow.Sphere := (0,F.tone (F.octave L + 1))
  have hq : q.2.val = F.period^(F.octave L)*F.period := by
    change F.period^(F.octave L + 1) = _
    rw [zpow_add₀ F.period_pos.ne',zpow_one]
  refine ⟨q,rfl,h₀.trans (hb.le.trans_eq hq.symm),?_,fun R hR => Far.encloses hf hp hl he hr hR rfl
    ⟨F.octave L + 1,rfl⟩ ?_⟩
  · rw [hq]
    exact (mul_le_mul_of_nonneg_right ha F.period_pos.le).trans_eq (by
      unfold L reachFactor
      ring)
  rw [hq]
  refine le_trans ?_ hb.le
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' hr.le) hf.le
  unfold L
  linarith only [ht,hm']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end

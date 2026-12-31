module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common price at one scale pays every choice of arm and the
initial central readout. Only the two initial and two final curvatures
are used, without measurability assumptions on the chosen frames. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Real Set Metric Biarc Loop.Time
open Pivot (Uniform fare)
open Pivot.Tent (Budget chip tip width turn angle arm cost)
open Strong.Hinge (Paid)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

def basic (L C : ℝ) := (4*Pivot.Tent.turn L/angle)*((10^15*log (exp 1/tip L))*C)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {X : H}
    {G : Ground H} {ξ : ℝ → H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {f g k j : Frame} {p q : ℝ × ℝ} {L t C a b u v w l T : ℝ}

structure Amount (X : H) (M : Set ℂ → VonNeumannAlgebra H) (t L C a u : ℝ) : Prop where
  nonzero : a ≠ 0
  nonnegative : 0 ≤ u
  total : basic L C ≤ u
  large : Paid X M t (Pivot.Tent.width L) a u
  positive : Paid X M (chip L/2) (4*tip L) a u
  negative : Paid X M (chip L/2) (4*tip L) (-a) u

theorem Amount.mono (h : Amount X M t L C a u) (hi : u ≤ v) : Amount X M t L C a v :=
  ⟨h.nonzero,h.nonnegative.trans hi,h.total.trans hi,h.large.mono hi,
    h.positive.mono hi,h.negative.mono hi⟩

theorem Amount.budget (h : Amount X M t L C a u) (k : Amount X M t L C b u)
    (ht : t ∈ Icc (10^16*L) arm) : Pivot.Tent.Budget X M a b L t u u u :=
  ⟨ht,h.negative,k.negative,h.positive,k.positive,k.large⟩

theorem Amount.bound (h : Amount X M t L C a u) (hL : 0 < L) :
    cost L C u u u ≤ ENNReal.ofReal (9*u) := by
  have hp := h.nonnegative
  have hf : fare angle (tip L) (Pivot.Tent.turn L) u C ≤ ENNReal.ofReal (2*u) := by
    rw [fare,← ENNReal.ofReal_mul (by unfold Pivot.Tent.turn angle; positivity)]
    change ENNReal.ofReal (basic L C) + _ ≤ _
    have hh := ENNReal.ofReal_le_ofReal h.total
    rw [two_mul,ENNReal.ofReal_add hp hp]
    exact add_le_add hh le_rfl
  refine (add_le_add (add_le_add (add_le_add hf hf) le_rfl) (add_le_add hf hf)).trans ?_
  have hu := mul_nonneg zero_le_two hp
  rw [← ENNReal.ofReal_add hu hu,← ENNReal.ofReal_add (by positivity) hp,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only)

structure Receipt (X : H) (M : Set ℂ → VonNeumannAlgebra H) (p q : ℝ × ℝ)
    (t L C u : ℝ) : Prop where
  scale : t ∈ Icc (10^16*L) arm
  left : Amount X M t L C p.1 u
  right : Amount X M t L C p.2 u
  left' : Amount X M t L C q.1 u
  right' : Amount X M t L C q.2 u

local notation "𝓜" => planeNet G.net

structure Setting (G : Ground H) (ξ : ℝ → H) (T C : ℝ) : Prop where
  source : ∃ τ V, Nonempty (Lower.Source G τ V)
  vacuum : Vacuum (ξ T)
  rotations : Corner.Rotations G ξ
  line : Disk.Rotation.Line G ξ
  circles : Corner.Circles G
  pos : 0 ≤ C
  uniform : Uniform (ξ T) (planeNet G.net) C

open Journey (old fresh initial)

theorem Journey.central [TopologicalSpace.SeparableSpace H]
    (h : Journey f p w l) (s : Setting G ξ T C)
    (hk : End f k p.1 w (-1)) (hj : End f j p.2 w 1)
    (hr : Receipt (ξ T) 𝓜 p (pair w l p) t (w/3) C u) :
    chargeAt (ξ T) (𝓜 (old f p w)) (𝓜 (initial f k j p w l))
      (𝓜 (f.disk w)).commutant ≤ ENNReal.ofReal (9*u) := by
  obtain ⟨_,_,⟨q⟩⟩ := s.source
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hi : initial f k j p w l ⊆ fresh f p w l := stage_subset h.mono
  have hp := div_pos h.size.1 (by norm_num : (0:ℝ) < 3)
  have read {g : Frame} {a b : ℝ} (c : Center f g a b w (old f p w))
      (ha : Amount (ξ T) 𝓜 t (w/3) C a u) (hb : Amount (ξ T) 𝓜 t (w/3) C b u) :
      chargeAt (ξ T) (𝓜 (old f p w)) (𝓜 (initial f k j p w l))
        (𝓜 (f.disk w)).commutant ≤ ENNReal.ofReal (9*u) := by
    have d := c.data h.north h.direction h.size ha.nonzero hb.nonzero
    exact (d.readout q s.vacuum s.rotations s.line s.circles s.pos s.uniform
      (ha.budget hb hr.scale) (h.first_slice c hk hj) h.old_open
      (stage_open h.old_open h.new_open _ _ _ _) (h.bound.subset hi) (h.seams m s.rotations).1
      subset_union_left (hi.trans inter_subset_left) (c.window h.size.1) (h.added c hk hj)).trans
        (ha.bound hp)
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (Biarc.gap h.launch)) with he|he
  · exact read (h.right_center he) hr.right hr.left
  exact read (h.left_center he) hr.left hr.right

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end

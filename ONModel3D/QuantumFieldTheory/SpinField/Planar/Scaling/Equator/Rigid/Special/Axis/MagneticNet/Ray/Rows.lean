module

public import UniqueCFT.Model.RowScale
public import UniqueCFT.Conformal.Modular.Sector.OpeningRate
public import UniqueCFT.Conformal.Modular.Table.Pulse
public import UniqueCFT.Entropy.Pulse.Short.Period
public import UniqueCFT.Entropy.Pulse.Short.Series
import UniqueCFT.Conformal.Modular.Table.Tile.Short.Cuts
import UniqueCFT.Conformal.Modular.Table.Tile.Short.Result
import UniqueCFT.Conformal.Strict.Result
import UniqueCFT.Entropy.Pulse.Extension

/-! One physical rail budget supplies the ordinary and marked pulse rows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Filter
open UniqueCFT.Geometry.Pulse UniqueCFT.Geometry.Wedge
open UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Table
open UniqueCFT.Entropy.Pulse.SharedRows
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {Ω : H} {G : Ground H}
    {R g h τ k z : ℝ} {φ : ℝ → ℝ}

theorem stages_tested {s : Speed R h τ k} {u : Frames N Ω h τ k}
    {c : DiskSeam u R} {V : RailMotion N Ω R} {r : RailSchedule N Ω R}
    {v : Vacuum Ω} (d : Stages c V s r v)
    (b : Short.Budget r v φ) (hg : Gluing N R h τ k) (hd : TubeDuality N s)
    (hf : ContactBound Ω (planeNet N) R g) {n : ℕ}
    (he : UniqueCFT.Geometry.Pulse.Short.fraction n = 1 - R * |k|) : Tile.Tested r v s := by
  have hr : (spatialGain Ω).Represents Ω := spatialRepresents v.unit
  have hx := d.extension hr hg hd hf (b.coarse s he)
  exact Tile.tested_of_synchronized (d.synchronized hr hg hd hx) hg hd hx (b.linear s he)

variable {r : RailSchedule G.net G.vacuum R} {v : Vacuum G.vacuum}

/-- The ordinary and modified cap estimates share the same step sizes and
the same vanishing error in the three short cuts. -/
theorem row_scale (hR : 0 < R) (a : ArmLaw (netContact G.vacuum (planeNet G.net) R) g)
    (b : Short.Budget r v φ) (l : Short.Line r v z) {n : ℕ} (hn : 0 < n)
    (ht : ∀ j, Tile.Tested r v (speed hR hn j)) :
    Nonempty (RowScale r v (shoulder n) (velocity R n) (-z + Short.error R φ n)) := by
  obtain ⟨e,he,hw⟩ := b.short_words hR (shoulder_pos n) (shoulder_lt hn) (subluminal hR hn) 16
  have hk := velocity_pos hR hn
  refine ⟨⟨hk,step,fun j => 3 * e (step j),8,by norm_num,step_small,?_,?_⟩⟩
  · simpa only [Function.comp_def, mul_zero, mul_div_assoc] using (he.comp step_small).const_mul 3
  · filter_upwards [step_small.eventually hw] with j hj
    let s := speed hR hn j
    exact ⟨s,ht j,b.guard l s (margin hR hn) hk (mean_margin hR n),
      b.modified l s (margin hR hn) hk (mean_margin hR n),
      (ht j).short_of_words a (hj s)⟩

/-- The disk rate uses the ordinary rows of the same schedule. -/
theorem opening_of_budget (hJ : Reflection G.net G.vacuum) (hR : 0 < R)
    (a : ArmLaw (netContact G.vacuum (planeNet G.net) R) z)
    (hz : armSlope (netContact G.vacuum (planeNet G.net) R) = z)
    (b : Short.Budget r v φ) (l : Short.Line r v z)
    (ht : ∀ n : ℕ, ∀ hn : 0 < n, ∀ j, Tile.Tested r v (speed hR hn j))
    (hc : ∀ L : ℝ, 0 < L → ∀ w : ℝ, R * |w| < 1 → ∀ i,
      Nonempty (CompactTests G.net (constantArm R L w i))) : OpeningRate G R := by
  have hn := tendsto_add_atTop_nat 1
  exact OpeningRate.of_families v hJ a hz (τ := fun n => shoulder (n+1))
    (k := fun n => velocity R (n+1)) hR
    (fun n => ⟨velocity_pos hR n.succ_pos,subluminal hR n.succ_pos⟩)
    ((mean_limit R).comp hn) (b.error_tendsto.comp hn)
    (fun n => (row_scale hR a b l n.succ_pos (ht _ n.succ_pos)).map fun p => p.family) hc

/-- Vanishing excess at the straight-arm slope gives marked experiments
for all integer plateau widths on the same physical schedule. -/
theorem marked_of_budget (K : Kinematics G) (D : CutData K.system)
    (V : RailMotion G.net G.vacuum R) (hR : 0 < R)
    (a : ArmLaw (netContact G.vacuum (planeNet G.net) R) g)
    (hz : armSlope (netContact G.vacuum (planeNet G.net) R) = z)
    (b : Short.Budget r v φ) (l : Short.Line r v z)
    (ht : ∀ n : ℕ, ∀ hn : 0 < n, ∀ j, Tile.Tested r v (speed hR hn j)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ R/8 ∧ ∀ m : ℕ, Nonempty (Marked K.system R (plateau c m)) := by
  have hc : 0 < R/8 := div_pos hR (by norm_num)
  refine ⟨R/8,hc,le_rfl,fun m => ?_⟩
  have hseries : Tile.Series r v (R/8 + (m : ℝ)) (plateau (R/8) m) z := by
    refine Tile.Series.of_sequence (mean_limit R) b.error_tendsto (Eventually.frequently ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (row_scale hR a b l hn (ht n hn)).map fun p => p.level _ _
  exact hseries.marked K D V a hz (Tile.plateau_change hc.le le_rfl m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

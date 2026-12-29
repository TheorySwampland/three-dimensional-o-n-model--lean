module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Head.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Index

/-! Transfer the price of the innermost sector to one reference sequence of openings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion


variable {S : Finset Sweep.Site → ℝ} {M β : ℝ}

open Leakage (slope_anti)
open Window.Pulse Potential

variable {z : ℝ}

private theorem head_mono (hs : StripEntropy S M) {u v : ℝ}
    (_hu : u ∈ Ioc (0:ℝ) (1/1000000)) (hv : v ∈ Ioc (0:ℝ) (1/1000000))
    (huv : u ≤ v) (t : ℝ) : smallCharge S u t ≤ smallCharge S v t := by
  have hp : v/4 ≤ 1 := by linarith only [hv.2]
  have ha (θ : ℝ) (hθ : θ ∈ Ioc 0 (v/4)) : 0 ≤ Inner.fullCharge S (exp t) θ :=
    charge_nonneg hs (exp_pos _) ⟨hθ.1,by linarith only [hθ.2,hp,pi_gt_three]⟩
  have hi := Sector.growth_integrable hp (Inner.measurable_fullCharge S _)
    (charge_integrable hs _ _) ha
  refine setIntegral_mono_set hi ?_
    (.of_forall fun _ hθ => Ioc_subset_Ioc_right (div_le_div_of_nonneg_right huv (by norm_num : (0:ℝ) ≤ 4)) hθ)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  exact mul_nonneg (Sector.growth_nonneg hθ.1.le) (ha _ hθ)

theorem opening_small (z : ℝ) (hz : exp z ≤ 1/2000000) (j : ℕ) :
    2*opening z j ∈ Ioc (0:ℝ) (1/1000000) :=
  ⟨mul_pos two_pos (exp_pos _), by linarith only [((opening_valid (B:=1/2000000) hz).valid j).2]⟩

theorem charge_shift (hs : StripEntropy S M) (hz : exp z ≤ 1/2000000)
    {w : ℝ} (hw : w ∈ Icc (z-16) z) (t : ℝ) (k m : ℕ) :
    (∑ j ∈ Finset.range m, ∫ s in Potential.band k,
      smallCharge S (2*opening w j) (t+s)) ≤
    ∑ j ∈ Finset.range m, ∫ s in Potential.band k,
      smallCharge S (2*opening z j) (t+s) := by
  have hw' := (exp_le_exp.mpr hw.2).trans hz
  refine Finset.sum_le_sum fun j _ =>
    integral_mono (Head.integrable hs (opening_small w hw' j) t k)
      (Head.integrable hs (opening_small z hz j) t k) (fun s =>
        head_mono hs (opening_small w hw' j) (opening_small z hz j) ?_ (t+s))
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub hw.2 le_rfl)) zero_le_two

theorem slope_shift (hs : StripEntropy S M) {w : ℝ} (hw : w ∈ Icc (z-16) z)
    (t : ℝ) (k m : ℕ) :
    (∫ s in Potential.band k, slope S (opening w m/2) (t+s)) ≤
      (∫ s in Potential.band k, slope S (opening z (m+1)/2) (t+s)) := by
  have hn (a : ℝ) (j : ℕ) : 0 ≤ opening a j/2 := (half_pos (exp_pos _)).le
  apply integral_mono (slope_integrable hs (hn w m) t k)
    (slope_integrable hs (hn z (m+1)) t k)
  intro s
  refine slope_anti hs (hn _ _) (div_le_div_of_nonneg_right ?_ zero_le_two) _
  rw [opening,opening,exp_le_exp,Window.aperture,Window.aperture,Nat.cast_succ]
  linarith only [hw.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end

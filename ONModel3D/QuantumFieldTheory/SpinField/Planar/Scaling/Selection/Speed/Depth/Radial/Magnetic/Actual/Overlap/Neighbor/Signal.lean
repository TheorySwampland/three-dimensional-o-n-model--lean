module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Crop.Result
import Mathlib.Tactic.Ring

/-! One step of the first trial is small enough to prescribe the second detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor

open Filter Finset Reference Asymptotics
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Residual (slice slot after Inside Budget)
open Jet (Fields Laws Series Solvers)
open Word.Arm (Sampling)
open Update.Power (Pair)
open scoped Classical

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m N n : ℕ} {K : Channel (width m) A}
    {κ r : ℝ} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {β : Group3 →* Equiv.Perm A} {g l : Filter ℕ} {y : ℕ → ℝ}
    {R S j : ℕ → ℕ} {p q : Time → Letters A} {Z : ℕ → ℕ → Letters A}
    {D : Detector A X} {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}
    {hz : ∀ s i, Lower (Z s i) κ} {hh : ∀ s i, Homogeneous (Z s i)}
    {u : ∀ n, Sampling X (n+1)} {w : Solvers Z S X}
    {Y : Fields X Z} {F : Laws A X S} {x : ℕ → X}
    {hq : ∀ s, Lower (q s) κ} {hq' : ∀ s, Homogeneous (q s)}


open MeasureTheory


variable (z : Jet.Series g R β hc hκ hz hh D hN hs u w r Y F)

def firstRow (F : Laws A X S) (R j : ℕ → ℕ) (x : ℕ → X) (y : ℕ → ℝ)
    (n s : ℕ) : Reverse.Row A (S (j s)) :=
  Polynomial.row (F (j s) (x s)) n (y s^16) (R (j s)+1)

def signal (D : Detector A X) (hN : D.sites ⊆ box N) (hs : ∀ i, N ≤ S i)
    (F : Laws A X S) (R j : ℕ → ℕ) (x : ℕ → X) (y : ℕ → ℝ) (n s : ℕ) :=
  Reverse.center D hN (hs (j s)) (firstRow F R j x y n s)

set_option maxHeartbeats 1800000 in
include z in
theorem signal_bound (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hR : Tendsto R g atTop) (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (n : ℕ) :
    ∀ᶠ s in l, ‖signal D hN hs F R j x y n s‖ ≤ y s^8 := by
  have hv (i : ℕ) := (z.stage i).tame z.built
  obtain ⟨k,a,_,h⟩ := Polynomial.leading_tame (N := n) («U» := Jet.input hκ hz Y F)
    (fun i _ => hv i)
  obtain ⟨d,_,h⟩ := h 2 le_rfl
  obtain ⟨C,hC,h⟩ := h 1 one_pos
  have he := Residual.absorb_nat hy (by decide : 8 < 16) (C*(1+N)^a*Sensor.weight D hN)
  filter_upwards [hj.eventually h,hy.pos,hy.zero.eventually_le_const one_pos,hx,he,
    (hR.comp hj).eventually (eventually_gt_atTop 0)] with s hp hy hu hx he hr
  have hpair : ‖(x s,y s^16)‖ ≤ 1 :=
    max_le hx (by rw [Real.norm_of_nonneg (pow_pos hy 16).le]; exact pow_le_one₀ hy.le hu)
  have hb := hp _ hpair (R (j s)) (by change 0 < R (j s) at hr; omega)
  rw [sub_self,Meet.Green.discount] at hb
  simp only [Int.natAbs_zero,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one] at hb
  have ht := (hb.scale (y s^16)).row
  rw [abs_of_pos (pow_pos hy _),← Polynomial.curve_eq] at ht
  have hrow : Reverse.Cost (Z (j s) (R (j s)+1)) k a (y s^16*C)
      (firstRow F R j x y n s) := by
    simpa only [Jet.curve,Prod.snd_sum,Prod.smul_snd,Jet.input,Jet.point,Jet.following,
      firstRow,Polynomial.row] using ht
  exact (Reverse.center_bound D hN (hs (j s)) (by positivity) hrow).trans
    ((by ring : y s^16*C*(1+N)^a*Sensor.weight D hN =
      C*(1+N)^a*Sensor.weight D hN*y s^16).le.trans he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor
end

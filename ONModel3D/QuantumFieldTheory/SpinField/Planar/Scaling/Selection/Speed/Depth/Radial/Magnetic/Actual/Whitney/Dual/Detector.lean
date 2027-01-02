module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Detector
import Mathlib.Tactic.Ring

/-! At the center, bounded cylinder estimates give the actual detector displacement with any fixed number of spare powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual

open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent ValidStep)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Update (Layers Invariant)
open Residual (slice after Rep)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}

open Actual.Stream (Data Match Ready)
open Actual.Overlap (Setting Trial Uniform)
variable {hhp : ∀ i, Homogeneous (p i)} {P : Time → Layers A}
    {G Gp : ∀ s : Time, Reverse.Row A (S s.1)}
    {Tp : ∀ s : Time, Update.Power.Pair A (S s.1)}

variable (h : Stream.Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)
    (f : Trial hc β hκ l y hq hh S H F T j)
    (g : Trial hc β hκ l y hp hhp S P Gp Tp j)

open Reverse (Test lift)

include h g in
theorem center_read (d : ℕ) :
    ∃ a : ℕ, ∀ᶠ s in l, Accurate (positive (hp (s,0)) hκ) (positive (hq (s,0)) hκ)
      (moved hκ hq p S Gp (s,0)) (Gp (s,0)) a (y s^d) := by
  obtain ⟨a,ha⟩ := read h g d 1 one_pos
  refine ⟨a,?_⟩
  filter_upwards [on_slice.mp ha,h.positive.large] with s hv hw
  exact hv 0 (by simpa only [Int.natAbs_zero,Nat.cast_zero,one_mul] using zero_le_one.trans hw)

include h g in
theorem center (d : ℕ) :
    ∀ᶠ s in l, ‖Reverse.center D hN (hs s) (moved hκ hq p S Gp (s,0)) -
      (Reverse.center D hN (hs s) (Gp (s,0)) + D.read (p (s,0)) - D.read (q (s,0)))‖ ≤ y s^d := by
  obtain ⟨a,ha⟩ := center_read h g (d+1)
  filter_upwards [ha,absorb_nat h.positive (Nat.lt_succ_self d)
    ((1+N)^a*Sensor.weight D hN)] with s ht hu
  rw [← Residual.center_average D hN (hs s) (positive (hp (s,0)) hκ),
    ← Residual.center_average D hN (hs s) (positive (hq (s,0)) hκ),
    ← map_add,← map_sub,← map_sub]
  rw [mul_comm,← mul_assoc,Sensor.weight,mul_sum] at hu
  rw [Reverse.center_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ => ?_).trans hu)
  rw [norm_smul,Real.norm_eq_abs,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.add_apply,
    Update.Clip.average_lift,Update.Clip.average_lift]
  exact mul_le_mul_of_nonneg_right
    (ht N (hs s) (Sensor.point x) (fun y => by rw [Sensor.point]; split <;> simp))
    (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual
end

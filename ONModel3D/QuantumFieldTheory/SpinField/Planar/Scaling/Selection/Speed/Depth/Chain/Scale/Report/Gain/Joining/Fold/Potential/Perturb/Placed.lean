module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Budget

/-! Place a signed perturbation at the same depth as the physical background. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Overlap.Neighbor (Position)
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


open Placement (pair_eq transfer nonlinear_eq move_bound eq_defect)
open MeasureTheory

variable {V : Fields X Z} {T : Laws A X S} {ξ : X} {J : ℕ}

def field (hκ : 0 < κ) (hz : ∀ s i, Lower (Z s i) κ) (Y V : Fields X Z)
    (R j : ℕ → ℕ) (y : ℕ → ℝ) (x : ℕ → X) (n J : ℕ) (s : Time) :=
  Placement.field hκ hz Y R j y x n s + y s.1^J • Placement.field hκ hz V R j y x n s

def row (F T : Laws A X S) (R j : ℕ → ℕ) (y : ℕ → ℝ) (x : ℕ → X) (n J : ℕ) (s : Time) :=
  Placement.row F R j y x n s + y s.1^J • Placement.row T R j y x n s

def force (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hz : ∀ s i, Lower (Z s i) κ)
    (Y : Fields X Z) (F : Laws A X S) (V : Fields X Z) (T : Laws A X S)
    (R j : ℕ → ℕ) (y : ℕ → ℝ) (x : ℕ → X) (n J : ℕ) (s : Time) :=
  forcing hc hκ (hz (j s.1)) (Y (j s.1) (x s.1)) (F (j s.1) (x s.1))
    (V (j s.1) (x s.1)) (T (j s.1) (x s.1)) (slot R j s)
    (Stream.orders n) n (y s.1^8) (y s.1^J)

local notation "H" => field hκ hz Y V R j y x n J
local notation "G" => row F T R j y x n J
local notation "U" => force hc hκ hz Y F V T R j y x n J
local notation "S₁" => S ∘ j

omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem paired (s : Time) (hi : Inside R j s) :
    Stream.pair (S := S₁) H G s =
    Jet.curve (Jet.point hκ (hz (j s.1)) (Y (j s.1) (x s.1)) (F (j s.1) (x s.1)) (slot R j s))
      n (y s.1^8) +
    y s.1^J • Jet.curve (Jet.point hκ (hz (j s.1)) (V (j s.1) (x s.1)) (T (j s.1) (x s.1))
      (slot R j s)) n (y s.1^8) := by
  rw [← pair_eq s hi,← pair_eq s hi]
  rfl

omit [Nonempty A] [Fintype A] [NormedSpace ℝ X] [MeasurableSingletonClass A] in
theorem bounded (h : Position l g y R j q Z x) :
    ∀ᶠ s in l, ‖(x s,y s)‖ ≤ 1 := by
  filter_upwards [h.small,h.scale.pos,h.scale.zero.eventually_le_const one_pos] with s hx hp hu
  exact max_le hx (by rw [Real.norm_of_nonneg hp.le]; exact hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end

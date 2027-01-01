module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Truncate
import Mathlib.Tactic.Positivity

/-! Place a finite polynomial on a recentered physical interval
and substitute an arbitrary normalized detector direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement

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

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m N n : ℕ} {K : Channel (width m) A}
    {κ r : ℝ} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {β : Group3 →* Equiv.Perm A} {g l : Filter ℕ} {y : ℕ → ℝ}
    {R S j : ℕ → ℕ} {p q : Time → Letters A} {Z : ℕ → ℕ → Letters A}
    {D : Detector A X} {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}
    {hz : ∀ s i, Lower (Z s i) κ} {hh : ∀ s i, Homogeneous (Z s i)}
    {u : ∀ n, Sampling X (n+1)} {w : Solvers Z S X}
    {Y : Fields X Z} {F : Laws A X S} {x : ℕ → X}
    {hq : ∀ s, Lower (q s) κ} {hq' : ∀ s, Homogeneous (q s)}

structure Point (l g : Filter ℕ) (y : ℕ → ℝ) (R j : ℕ → ℕ)
    (p q : Time → Letters A) (Z : ℕ → ℕ → Letters A) (D : Detector A X) (x : ℕ → X) : Prop where
  scale : PositiveScale l y
  tends : Tendsto j l g
  room : window y =o[l] fun s => (R (j s):ℝ)
  small : ∀ᶠ s in l, ‖x s‖ ≤ 1
  signal : ∀ᶠ s in l, y s^8 • x s = D.read (p (s,0)) - D.read (q (s,0))
  letters : ∀ B > (0:ℝ), ∀ᶠ s in slice l y B, q s = Z (j s.1) (slot R j s)

def field (hκ : 0 < κ) (hz : ∀ s i, Lower (Z s i) κ) (Y : Fields X Z)
    (R j : ℕ → ℕ) (y : ℕ → ℝ) (x : ℕ → X) (n : ℕ) (s : Time) : Update.Layers A :=
  Polynomial.field hκ (hz (j s.1)) (Y (j s.1) (x s.1)) n (y s.1^8) (slot R j s)

def row (F : Laws A X S) (R j : ℕ → ℕ) (y : ℕ → ℝ) (x : ℕ → X)
    (n : ℕ) (s : Time) : Reverse.Row A (S (j s.1)) :=
  Polynomial.row (F (j s.1) (x s.1)) n (y s.1^8) (slot R j s)

def force (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hz : ∀ s i, Lower (Z s i) κ)
    (Y : Fields X Z) (F : Laws A X S) (R j : ℕ → ℕ) (y : ℕ → ℝ) (x : ℕ → X)
    (n : ℕ) (s : Time) : Pair A (S (j s.1)) :=
  Polynomial.force hc hκ (hz (j s.1)) (Y (j s.1) (x s.1)) (F (j s.1) (x s.1))
    n (y s.1^8) (slot R j s)

namespace Point

variable (h : Point l g y R j p q Z D x)

omit [MeasurableSingletonClass A] in
include h in
theorem interior (B : ℝ) : ∀ᶠ s in slice l y B, Inside R j s :=
  Residual.inside h.scale h.room B

omit [MeasurableSingletonClass A] in
include h in
theorem following (B : ℝ) (hB : 0 < B) :
    ∀ᶠ s in slice l y B, q (after s) = Z (j s.1) (slot R j s + 1) := by
  filter_upwards [(Residual.next_slice h.scale B).eventually (h.letters (B+1) (by positivity)),
    h.interior B] with s hs hi
  rw [hs,hi.step]
  rfl

omit [MeasurableSingletonClass A] in
include h in
theorem bounded : ∀ᶠ s in l, ‖(x s,y s^8)‖ ≤ 1 := by
  filter_upwards [h.small,h.scale.pos,h.scale.zero.eventually_le_const one_pos] with s hx hp hu
  exact max_le hx (by rw [Real.norm_of_nonneg (pow_pos hp 8).le]; exact pow_le_one₀ hp.le hu)

end Point

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement.Result

/-! Place a prescribed direction in the series independently of a detector signal. -/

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


structure Position (l g : Filter ℕ) (y : ℕ → ℝ) (R j : ℕ → ℕ)
    (q : Time → Letters A) (Z : ℕ → ℕ → Letters A) (x : ℕ → X) : Prop where
  scale : PositiveScale l y
  tends : Tendsto j l g
  room : window y =o[l] fun s => (R (j s):ℝ)
  small : ∀ᶠ s in l, ‖x s‖ ≤ 1
  letters : ∀ B > (0:ℝ), ∀ᶠ s in slice l y B, q s = Z (j s.1) (slot R j s)

namespace Position

variable (h : Position l g y R j q Z x)

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [NormedSpace ℝ X] in
include h in
theorem interior (B : ℝ) : ∀ᶠ s in slice l y B, Inside R j s :=
  Residual.inside h.scale h.room B

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [NormedSpace ℝ X] in
include h in
theorem following (B : ℝ) (hB : 0 < B) :
    ∀ᶠ s in slice l y B, q (after s) = Z (j s.1) (slot R j s + 1) := by
  filter_upwards [(Residual.next_slice h.scale B).eventually (h.letters (B+1) (by positivity)),
    h.interior B] with s hs hi
  rw [hs,hi.step]
  rfl

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [NormedSpace ℝ X] in
include h in
theorem bounded : ∀ᶠ s in l, ‖(x s,y s^8)‖ ≤ 1 := by
  filter_upwards [h.small,h.scale.pos,h.scale.zero.eventually_le_const one_pos] with s hx hp hu
  exact max_le hx (by rw [Real.norm_of_nonneg (pow_pos hp 8).le]; exact pow_le_one₀ hp.le hu)

end Position

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor
end

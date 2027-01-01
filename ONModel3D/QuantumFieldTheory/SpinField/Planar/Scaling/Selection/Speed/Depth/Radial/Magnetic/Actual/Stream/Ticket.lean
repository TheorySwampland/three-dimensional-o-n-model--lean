module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Adjust
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Subtract

/-! A scalable input to the interior estimate. The field is already
divided by the current power, and the exact shift certificate permits
returning to the original representatives at the end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream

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

open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Step Start)
open Residual (subinterval next_slice)

variable {U : Time → Layers A} {G : ∀ s : Time, Reverse.Row A (S s.1)}
    {b c d e : ℝ} {u v a M J t : ℕ}

structure Ticket (β : Group3 →* Equiv.Perm A) (hc : Meet.Mixing.Interior K)
    (hκ : 0 < κ) (y : ℕ → ℝ) (hq : ∀ s, Lower (q s) κ) (hh : ∀ s, Homogeneous (q s))
    (S : ℕ → ℕ) (V H U : Time → Layers A) (G : ∀ s : Time, Reverse.Row A (S s.1))
    (k M n a : ℕ) (d b c e : ℝ) (u v : ℕ) (s : Time) : Prop where
  field : Decays (q s) (2*k) d 1 (U s)
  shifts : Shifts (hh s) (2*k) b (y s.1^(-(u:ℝ)))
    (summed (q s) (V s) - summed (q s) (H s) - y s.1^n • summed (q s) (U s))
  start : Start β (q s) (U s) M d (1+1)
  step : Step β K (q s) (q (after s)) (U s) (U (after s)) k M c
    (y s.1^((15:ℝ)/8)) e (y s.1^(-(v:ℝ)))
  row : Cost (q s) k a (y s.1)⁻¹ (dual y n S G s)
  error : Cost (q s) k a (y s.1^((3:ℝ)/2))
    (rowError hc hκ hq (S := S) U (dual y n S G) s)

def Ready (β : Group3 →* Equiv.Perm A) (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (l : Filter ℕ) (y : ℕ → ℝ) (hq : ∀ s, Lower (q s) κ) (hh : ∀ s, Homogeneous (q s))
    (S : ℕ → ℕ) (V H : Time → Layers A) (G : ∀ s : Time, Reverse.Row A (S s.1))
    (k M n : ℕ) (B : ℝ) : Prop :=
  ∃ U : Time → Layers A, ∃ a ≥ 4, ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∃ c > (0:ℝ), ∃ e > (0:ℝ),
    ∃ u v : ℕ, ∀ᶠ s in slice l y B, Ticket β hc hκ y hq hh S V H U G k M n a d b c e u v s

omit [Nonempty A] in
theorem Choice.scaled {s : Time}
    (h : Choice β (hh s) J n d b u (y s.1) (V s) (H s) (U s)) (hp : 0 < y s.1) :
    Decays (q s) (2*J) d 1 (Stream.scaled y n U s) := by
  have ht := h.field.scale (y s.1^n)⁻¹
  rw [abs_of_pos (inv_pos.mpr (pow_pos hp n)),inv_mul_cancel₀ (pow_pos hp n).ne'] at ht
  exact ht

omit [Nonempty A] in
theorem scaled_cost {s : Time}
    (h : Cost (q s) k a (y s.1^n) (G s)) (hp : 0 < y s.1) :
    Cost (q s) k a 1 (dual y n S G s) := by
  have ht := Update.Clip.scale_cost h (y s.1^n)⁻¹
  rw [abs_of_pos (inv_pos.mpr (pow_pos hp n)),inv_mul_cancel₀ (pow_pos hp n).ne'] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream
end

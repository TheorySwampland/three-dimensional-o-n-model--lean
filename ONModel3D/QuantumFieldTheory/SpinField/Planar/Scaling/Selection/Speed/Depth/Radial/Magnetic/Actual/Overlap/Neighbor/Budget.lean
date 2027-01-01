module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Position

/-! Small and high-order prices for an arbitrary polynomial direction. -/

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


open Placement (field row force pair_eq transfer nonlinear_eq move_bound eq_defect)
open MeasureTheory

variable (h : Position l g y R j q Z x)
    (z : Jet.Series g R β hc hκ hz hh D hN hs u w r Y F)

local notation "H" => field hκ hz Y R j y x n
local notation "G" => row F R j y x n
local notation "U" => force hc hκ hz Y F R j y x n
local notation "S₁" => S ∘ j


include h z in
theorem small (n : ℕ) : ∃ k ≥ 2, ∀ B > (0:ℝ),
    Budget (I := Time) (A := A) (slice l y B) (fun s => y s.1) q (q ∘ after) (S := fun s => S (j s.1))
      (fun s => Stream.pair (S := S₁) (field hκ hz Y R j y x n) (row F R j y x n) s) 7 k := by
  have hv (i : ℕ) := (z.stage i).tame z.built
  obtain ⟨k,hk,hu⟩ := Residual.pull h.scale h.room h.tends h.bounded
    (Polynomial.leading_tame (N := n) («U» := Jet.input hκ hz Y F) (fun i _ => hv i))
    8 7 (by decide)
  refine ⟨k,hk,fun B hB => Placement.transfer (hu B hB) (h.letters B hB) (h.following B hB) ?_⟩
  filter_upwards [h.interior B] with s hi
  rw [pair_eq s hi,Polynomial.curve_eq]
  rfl

include h z in
theorem high [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in g, ∀ i < 2*R s, Update.Ring.Step ν hc (Z s i) (Z s (i+1)) η)
    (hq : ∀ s, Lower (q s) κ) :
    ∃ k ≥ 2, ∀ B > (0:ℝ),
      Budget (I := Time) (A := A) (slice l y B) (fun s => y s.1) (q ∘ after) q (S := fun s => S (j s.1))
        (fun s => Stream.terms hc hκ hq (fun t => S (j t)) n s
          (Stream.pair (S := S ∘ j) H G s) - U s) n k := by
  have hv (i : ℕ) := (z.stage i).tame z.built
  let hp := fun s i => positive (hz s i) hκ
  have he := Polynomial.tail_tame (N := n) («U» := Jet.input hκ hz Y F)
    hr ht hp (fun s i => hp s (i+1)) (fun i _ => hv i) (Stream.orders n)
  obtain ⟨k,hk,hu⟩ := Residual.pull h.scale h.room h.tends h.bounded he
    (8*(n+1)) n (by omega)
  refine ⟨k,hk,fun B hB => Placement.transfer (hu B hB) (h.following B hB) (h.letters B hB) ?_⟩
  filter_upwards [h.interior B,h.letters B hB,h.following B hB] with s hi hs' hf
  rw [Stream.terms,pair_eq s hi,nonlinear_eq _ _ (hp (j s.1) (slot R j s))
    (hp (j s.1) (slot R j s+1)) hs' hf,force,pow_mul]
  exact Polynomial.error hc hκ (hz (j s.1)) (Y (j s.1) (x s.1)) (F (j s.1) (x s.1))
    (slot R j s) (Stream.orders n) n (Stream.orders_ge n) (y s.1^8)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor
end

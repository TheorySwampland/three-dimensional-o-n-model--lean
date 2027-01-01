module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Backward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Placed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Equation

/-! Align the perturbed detector exactly with the detector of the displaced honest series. -/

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

variable (h : Position l g y R j q Z x) (z : Jet.Series g R β hc hκ hz hh D hN hs u w r Y F)
    (b : Column g R β hc hκ hz hh D hN hs ξ Y F V T)

local notation "H" => field hκ hz Y V R j y x n J
local notation "G" => row F T R j y x n J
local notation "U" => force hc hκ hz Y F V T R j y x n J
local notation "S₁" => S ∘ j

include h z b

theorem invariant (n J : ℕ) (B : ℝ) :
    ∀ᶠ s in slice l y B, Update.Invariant β (field hκ hz Y V R j y x n J s) := by
  filter_upwards [h.interior B,(Residual.time_limit l y B).eventually
    (h.tends.eventually ((Polynomial.Series.equations z n).and (equations b n)))]
    with s hi ht
  exact Residual.invariant_sum ((ht.1 (x s.1) (y s.1^8)).1 _ hi.upper.le)
    (Jet.symmetric_scale ((ht.2 (x s.1) (y s.1^8)).1 _ hi.upper.le) _)

theorem reverse [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    (hq : ∀ s, Lower (q s) κ) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ s in slice l y B, Stream.rowError hc hκ hq (S := S₁) H G s = (U s).2 := by
  filter_upwards [h.interior B,h.letters B hB,(Residual.time_limit l y B).eventually
    (h.tends.eventually ((Polynomial.Series.equations z n).and (equations b n)))]
    with s hi hl ht
  let i := slot R j s
  let a := y s.1^J
  let t := y s.1^8
  let B₀ := Placement.field hκ hz Y R j y x n
  let B₁ := Placement.field hκ hz V R j y x n
  let L₀ := Placement.row F R j y x n
  let L₁ := Placement.row T R j y x n
  have h₀ : (G s,Stream.pair (S := S₁) H G s) =
      (L₀ s,Stream.pair (S := S₁) B₀ L₀ s) + a • (L₁ s,Stream.pair (S := S₁) B₁ L₁ s) := rfl
  rw [Stream.rowError,eq_defect _ (hz (j s.1) i) hl,h₀,map_add,map_smul]
  simp only [B₀,B₁,L₀,L₁,Stream.pair,Placement.row,Placement.field,hi.step,
    force,forcing,Prod.snd_add,Prod.smul_snd,add_zero]
  exact congrArg₂ (· + ·) ((ht.1 (x s.1) t).2.1 i hi.upper)
    (congrArg (a • ·) ((ht.2 (x s.1) t).2.1 i hi.upper))

theorem anchor (hn : 0 < n) (J : ℕ) :
    ∀ᶠ s in l, Reverse.center D hN (hs (j s))
      (row F T R j y x n J (s,0)) =
        Reverse.center D hN (hs (j s))
          (Placement.row F R j y (fun s => x s + y s^J • ξ) n (s,0)) := by
  filter_upwards [h.tends.eventually ((Polynomial.Series.equations z n).and (equations b n))]
    with s he
  have ht : slot R j (s,0) = R (j s) := by simp [slot]
  simp only [row,Placement.row,ht,map_add,map_smul]
  rw [(he.1 _ _).2.2 hn,(he.2 _ _).2.2 hn,(he.1 _ _).2.2 hn,smul_add,smul_comm (y s^J)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end

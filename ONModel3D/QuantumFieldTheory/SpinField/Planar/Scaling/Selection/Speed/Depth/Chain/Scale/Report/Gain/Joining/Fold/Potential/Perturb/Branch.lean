module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Drift

/-! Separate the background force, the signed force and the correction before summing the physical layers. -/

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

open Actual.Polynomial (Converges)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Balance (ApproxShifts display)

local notation "H₀" => Placement.field hκ hz Y R j y x n
local notation "H₁" => Placement.field hκ hz V R j y x n
local notation "Q₀" => Placement.force hc hκ hz Y F R j y x n

def branch (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hz : ∀ s i, Lower (Z s i) κ)
    (Y : Fields X Z) (F : Laws A X S) (V : Fields X Z) (T : Laws A X S)
    (R j : ℕ → ℕ) (y : ℕ → ℝ) (x : ℕ → X) (n : ℕ) (s : Time) :=
  column hc hκ (hz (j s.1)) (Y (j s.1) (x s.1)) (F (j s.1) (x s.1))
    (V (j s.1) (x s.1)) (T (j s.1) (x s.1)) (slot R j s) n (y s.1^8)

def correction (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hz : ∀ s i, Lower (Z s i) κ)
    (Y V : Fields X Z) (R j : ℕ → ℕ) (y : ℕ → ℝ) (x : ℕ → X) (n : ℕ) (s : Time) :=
  drift hc (positive (hz (j s.1) (slot R j s)) hκ) (z := Z (j s.1) (slot R j s+1))
    (Stream.orders n) (Placement.field hκ hz Y R j y x n s) (Placement.field hκ hz V R j y x n s)

local notation "Q₁" => branch hc hκ hz Y F V T R j y x n
local notation "W₀" => correction hc hκ hz Y V R j y x n

omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem force_eq (s : Time) :
    (U s).1 = (Q₀ s).1 + y s.1^J • ((Q₁ s).1 + W₀ s) := by
  simp only [force,forcing,Placement.force,Polynomial.force,branch,column,correction,
    Placement.field,Polynomial.field,Prod.fst_add,Prod.smul_fst,Jet.curve,Prod.fst_sum,Jet.point]

include h in
omit [Nonempty A] [NormedSpace ℝ X] in
theorem field_price (hv : ∀ i, Jet.Tame g R Z (Jet.following Z) (Jet.input hκ hz Y F i))
    {k : ℕ} (hk : 2 ≤ k) (n : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ d > (0:ℝ), ∀ᶠ s in slice l y B, Decays (q s) k d 1
      (Placement.field hκ hz Y R j y x n s) := by
  obtain ⟨_,_,hu⟩ := Residual.pull h.scale h.room h.tends h.bounded
    (Polynomial.leading_tame (N := n) («U» := Jet.input hκ hz Y F) (fun i _ => hv i))
    8 7 (by decide)
  obtain ⟨d,hd,hu⟩ := (hu B hB).field k hk
  refine ⟨d,hd,?_⟩
  have hy := Residual.scale_slice h.scale B
  filter_upwards [hu,h.letters B hB,hy.pos,hy.zero.eventually_le_const one_pos]
    with s hs hl hy hu
  rw [hl]
  rw [← Polynomial.curve_eq] at hs
  have he := hs.mono le_rfl le_rfl (pow_le_one₀ hy.le hu)
  simpa only [Jet.curve,Prod.fst_sum,Prod.smul_fst,Jet.input,Jet.point,
    Placement.field,Polynomial.field] using he

include h z b in
set_option maxHeartbeats 1500000 in
theorem branch_sum {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}
    (hr : Update.Ring.Physical ν η) (he : Screen ν η)
    (ht : ∀ᶠ s in g, ∀ i < 2*R s, Update.Ring.Step ν hc (Z s i) (Z s (i+1)) η)
    {B : ℝ} (hB : 0 < B) :
    ∀ᶠ s in slice l y B, Converges (q (after s)) (Q₁ s).1 (summed (q (after s)) (Q₁ s).1) := by
  have he := eventually_all.mpr fun i : Fin n => source_converges z b hr he ht i.val
  have hp := Residual.time_limit l y B
  filter_upwards [h.interior B,h.following B hB,hp.eventually h.small,
    hp.eventually (h.tends.eventually he)] with s hi hq hx he
  rw [hq]
  exact series (fun i => source hc hκ (hz (j s.1)) (Y (j s.1) (x s.1)) (F (j s.1) (x s.1))
    (V (j s.1) (x s.1)) (T (j s.1) (x s.1)) i (slot R j s))
    (N := n) (fun i hi' => he ⟨i,hi'⟩ _ hx _ hi.upper) (y s.1^8)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end

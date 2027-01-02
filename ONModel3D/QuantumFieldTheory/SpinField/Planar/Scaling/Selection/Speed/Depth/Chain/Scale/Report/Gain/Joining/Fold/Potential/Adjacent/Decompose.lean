module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Place
import Mathlib.Tactic.Positivity

/-! Separate the marked finite source from its true higher order tail on the moving interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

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


open Exact (Local Normal Evolves)
open Actual.Polynomial (Converges)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Residual (scale_slice time_limit)
open scoped RealInnerProductSpace

local notation "H₀" => Placement.field hκ hz Y R j y x n
local notation "H₁" => Placement.field hκ hz V R j y x n
local notation "Q₁" => Perturb.branch hc hκ hz Y F V T R j y x n

open NonGaussian
open Actual.Update (Layers)
open Actual.Update.Ring (Step)
open Exact (term total)
open Actual.Overlap (Setting)
open Residual (absorb_nat)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η B : ℝ} {k : ℕ}
    (hr : Update.Ring.Physical ν η) (he : Screen ν η)
    (ht : ∀ᶠ s in g, ∀ i < 2*R s, Update.Ring.Step ν hc (Z s i) (Z s (i+1)) η)

omit [Nonempty A] in
theorem forward_cast {p p' z z' : Letters A} (hp : ∀ V x, 0 < entries p V x)
    (hp' : ∀ V x, 0 < entries p' V x) (he : p = p') (hf : z = z') (hc : Meet.Mixing.Interior K)
    (n : ℕ) (H V : Layers A) :
    forward hc hp z n H V = forward hc hp' z' n H V := by
  subst p' z'
  rfl

omit [Nonempty A] in
set_option maxHeartbeats 1300000 in
theorem expand {p : ℕ → Letters A} {S : ℕ} (hc : Meet.Mixing.Interior K)
    (hκ : 0 < κ) (hp : ∀ i, Lower (p i) κ)
    (Y V : Jet.Field p) (F T : Jet.Law A S) (i n : ℕ) (y : ℝ) :
    (∑ d ∈ range n, forward hc (positive (hp i) hκ) (p (i+1)) (d+1)
      (Polynomial.field hκ hp Y n (y^8) i) (Polynomial.field hκ hp V n (y^8) i)) -
    (Perturb.column hc hκ hp Y F V T i n (y^8)).1 =
    (y^(8*(n+1)) • Perturb.tail (Jet.point hκ hp Y F i) (Jet.point hκ hp V T i)
      (Perturb.marked hc (positive (hp i) hκ) (positive (hp (i+1)) hκ) S) n n (y^8)).1 := by
  have hu := congrArg Prod.fst (Perturb.error hc hκ hp Y F V T i n n le_rfl (y^8))
  rw [pow_mul]
  simpa only [Prod.fst_sub,Prod.fst_sum,Perturb.marked,Potential.direction,
    Perturb.column,Jet.curve,Prod.smul_fst,Jet.point,Polynomial.field] using hu

include h z b hr he ht in
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4096 in
theorem layer_error (hq : ∀ s, Lower (q s) κ) (hk : 2 ≤ k) (hB : 0 < B) (n : ℕ) :
    ∃ d > (0:ℝ), ∀ᶠ s in slice l y B, Decays (q (after s)) k d (y s.1^n)
      ((∑ i ∈ range n, forward hc (positive (hq s) hκ) (q (after s)) (i+1) (Placement.field hκ hz Y R j y x n s) (Placement.field hκ hz V R j y x n s)) -
        (Perturb.branch hc hκ hz Y F V T R j y x n s).1) := by
  let hp := fun s i => positive (hz s i) hκ
  have ha := Perturb.tail_tame (N := n) («U» := Jet.input hκ hz Y F) (V := Jet.input hκ hz V T)
    hr he ht hp (fun s i => hp s (i+1)) (fun i _ => (z.stage i).tame z.built)
    (fun i _ => b.tame i) n
  obtain ⟨_,_,hu⟩ := Residual.pull h.scale h.room h.tends h.bounded ha (8*(n+1)) n (by omega)
  obtain ⟨d,hd,hg⟩ := (hu B hB).field k hk
  refine ⟨d,hd,?_⟩
  filter_upwards [hg,h.letters B hB,h.following B hB] with s hg hl hf
  have he (i : ℕ) := forward_cast (positive (hq s) hκ) (hp (j s.1) (slot R j s)) hl hf hc
    (i+1) (Placement.field hκ hz Y R j y x n s) (Placement.field hκ hz V R j y x n s)
  simp_rw [he]
  rw [Perturb.branch,Placement.field,Placement.field]
  erw [expand hc hκ (hz (j s.1)) (Y (j s.1) (x s.1)) (V (j s.1) (x s.1))
    (F (j s.1) (x s.1)) (T (j s.1) (x s.1)) (slot R j s) n (y s.1),hf]
  exact hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end

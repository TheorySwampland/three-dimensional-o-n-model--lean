module

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement.Tail

/-! The recentered polynomial supplies all hypotheses on the
comparison side, including the exact row seen at time zero. -/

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

variable (h : Point l g y R j p q Z D x)
    (z : Jet.Series g R β hc hκ hz hh D hN hs u w r Y F)

local notation "H" => field hκ hz Y R j y x n
local notation "G" => row F R j y x n
local notation "U" => force hc hκ hz Y F R j y x n
local notation "S₁" => S ∘ j


open MeasureTheory

include h z

theorem converges (B : ℝ) (hB : 0 < B) :
    ∀ᶠ s in slice l y B, HasSum
      (fun v => (Hilbert.tests (q (after s))).expand (box v) ((U s).1 v))
      (summed (q (after s)) (U s).1) := by
  have he := eventually_all.mpr fun i : Fin n => Polynomial.Series.source_converges z i.val
  have hp := Residual.time_limit l y B
  filter_upwards [h.interior B,h.following B hB,hp.eventually h.small,
    hp.eventually (h.tends.eventually he)] with s hi hq hx he
  let a (i : Fin n) := (y s.1^8)^(i.val+1)
  have hc (i : Fin n) := he i _ hx _ hi.upper
  unfold Polynomial.Converges at hc
  have ht := hasSum_sum (s := univ) fun i _ => (hc i).const_smul (a i)
  rw [hq]
  simp only [force,Polynomial.force,Jet.curve,Prod.fst_sum,Prod.smul_fst]
  rw [Polynomial.Converges.sum (fun i : Fin n => he i _ hx _ hi.upper) a]
  refine ht.congr_fun fun v => ?_
  simp only [a,Finset.sum_apply,Pi.smul_apply,← Meet.Correction.expand_apply,map_sum,map_smul]

theorem result [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in g, ∀ i < 2*R s, Update.Ring.Step ν hc (Z s i) (Z s (i+1)) η)
    (hq : ∀ s, Lower (q s) κ) (hq' : ∀ s, Homogeneous (q s)) (hn : 0 < n) :
    Stream.Guess hc β hκ l y p hq hq' D hN (S := S ∘ j) (fun s => hs (j s)) H G U n :=
  ⟨small h z n,high h z hr ht hq,converges h z,(fun B _ => symmetric h z B),
    forward h z hq hq' hn,reverse h z hq,center h z hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement
end

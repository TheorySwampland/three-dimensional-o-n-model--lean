module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Placed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Column

/-! Uniform smallness and the high-order residual on every fixed logarithmic interval of the perturbed series. -/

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

theorem small (n J : ℕ) : ∃ k ≥ 2, ∀ B > (0:ℝ),
    Budget (I := Time) (A := A) (slice l y B) (fun s => y s.1) q (q ∘ after)
      (S := fun s => S (j s.1))
      (fun s => Stream.pair (S := S₁) (field hκ hz Y V R j y x n J) (row F T R j y x n J) s)
        7 k := by
  have ha := sample_tame (N := n) («U» := Jet.input hκ hz Y F) (V := Jet.input hκ hz V T)
    (fun i _ => (z.stage i).tame z.built) (fun i _ => b.tame i) J
  obtain ⟨k,hk,hu⟩ := Residual.pull h.scale h.room h.tends (bounded h) ha 8 7 (by decide)
  refine ⟨k,hk,fun B hB => Placement.transfer (hu B hB) (h.letters B hB) (h.following B hB) ?_⟩
  filter_upwards [h.interior B] with s hi
  rw [paired s hi,sample_eq]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
theorem tight [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}
    (hr : Update.Ring.Physical ν η) (he : Screen ν η)
    (ht : ∀ᶠ s in g, ∀ i < 2*R s, Update.Ring.Step ν hc (Z s i) (Z s (i+1)) η)
    (hq : ∀ s, Lower (q s) κ) (hJ : n+1 ≤ J*2) :
    ∃ k ≥ 2, ∀ B > (0:ℝ),
      Budget (I := Time) (A := A) (slice l y B) (fun s => y s.1) (q ∘ after) q
        (S := fun s => S (j s.1))
        (fun s => Stream.terms hc hκ hq (fun t => S (j t)) n s
          (Stream.pair (S := S₁) H G s) - U s) n k := by
  let hp := fun s i => positive (hz s i) hκ
  have ha := high_tame (N := n) («U» := Jet.input hκ hz Y F) (V := Jet.input hκ hz V T)
    hc hp (fun s i => hp s (i+1)) hr he ht (fun i _ => (z.stage i).tame z.built)
    (fun i _ => b.tame i) (Stream.orders n) J
  obtain ⟨k,hk,hu⟩ := Residual.pull h.scale h.room h.tends (bounded h) ha (n+1) n (by omega)
  refine ⟨k,hk,fun B hB => Placement.transfer (hu B hB) (h.following B hB) (h.letters B hB) ?_⟩
  filter_upwards [h.interior B,h.letters B hB,h.following B hB] with s hi hs' hf
  rw [Stream.terms,paired s hi,nonlinear_eq _ _ (hp (j s.1) (slot R j s))
    (hp (j s.1) (slot R j s+1)) hs' hf,force,high_eq _ _ _ _ _ _ _ _ _ _ _ hJ]
  exact equation hc hκ (hz (j s.1)) (Y (j s.1) (x s.1)) (F (j s.1) (x s.1))
    (V (j s.1) (x s.1)) (T (j s.1) (x s.1)) (slot R j s)
    (Stream.orders n) n (Stream.orders_ge n) (y s.1^8) (y s.1^J)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end

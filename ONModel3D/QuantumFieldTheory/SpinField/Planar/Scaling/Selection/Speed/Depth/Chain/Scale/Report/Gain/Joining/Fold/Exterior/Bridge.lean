module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Deviation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the same half-box field on both sides of the physical change of observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Ladder (Level)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} {m n N L k : ℕ} {D U : Finset Site}
    {ν : ProbabilityMeasure Ω}
    {δ ε κ c C M B ρ : ℝ}
open Update (Layers)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
variable {H : Layers A} {r : ℕ} {a d T : ℝ}
open PowerSeries WordJet WordJet.Refine
open Marginal (energySeries energy_zero energy_succ weight_one)
open Marginal.Correction (stack reciprocal project_inverse weight_bound)
variable {G : ℕ → Layers A}
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    {P : Sensor A 0 L} {f : Word A n → Direction}

def bill (k r n : ℕ) (C a d c B : ℝ) :=
  penalty k a*B*exp (-(d/32*n)) + loss k C (2*cover k a)*B*exp (-(rate r c*n)) +
    penalty k a*B*exp (-(d/32*n))

set_option maxHeartbeats 850000 in
theorem bridge (hs : Ring ν δ c C) (hC : 0 ≤ C)
    (h : Reported ν q P κ ε) (hε : ε ≤ δ) (hD : D ⊆ box (n/4)) (hn : 32 ≤ n)
    (hN : n ≤ N) (hr : 0 < r) (hd : 0 < d) (hh : Homogeneous q)
    (hM : 1 ≤ M) (hB : 0 < B)
    (hH : ∀ i < k, Decays q (order k r) d M (G i))
    (hf : BoundedJet (table q h.entries_pos (box n)) k (input k r) B f)
    (hF : Local k f)
    (hz : (1+(N:ℝ))*M ≤ a) :
    let p := table q h.entries_pos (box N)
    let p' := table q h.entries_pos (box n)
    let π := (Meet.Reading.project (box_subset hN) : Word A N → Word A n)
    BoundedJet p k r (bill k r n C a d c B)
      (fun x => conditional p.mass (read D) (Marginal.weight G N) (f ∘ π) x -
        conditional p'.mass (read D) (Marginal.weight G n) f (π x)) := by
  intro p p' π
  have hp : 1 ≤ a := (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) hM).trans hz
  have hi : ∀ g, p.mean (g ∘ π) = p'.mean g := Word.Survey.push_project q _
  have hL := size_mono hM hz hN
  have ht : 0 < input k r := (by omega : 0 < 16*r).trans_le (fit k r)
  have ho := deviation h.entries_pos hh hr hd hM hH hz hN hD hB
    ((bounded_pull hi ht k f).mpr hf)
  have hu := deviation h.entries_pos hh hr hd hM hH hL (le_refl n) hD hB hf
  have hv := (bounded_pull hi hr k _).mpr hu
  have hw := half_bound h.entries_pos hh hr hd hM hH hL (le_refl n) ht le_rfl
  have hm := test hs hC h hε hD hn (box_subset hN) hr (cover_one k hp) hB hf hw
    (fun _ => weight_one ..) hF (half_local G k n)
  have h₁ : half G (le_refl n) ∘ π = half G hN := rfl
  change BoundedJet p _ _ _ (fun x =>
    conditional p.mass (read D) (half G (le_refl n) ∘ π) (f ∘ π) x -
    conditional p'.mass (read D) (half G (le_refl n)) f (π x)) at hm
  rw [h₁] at hm
  refine Moment.dom ((ho.plus hm hr).minus hv hr) fun x =>
    le_of_eq (congrArg abs (congrArg (testNorm k 1) ?_))
  simp only [Function.comp_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end

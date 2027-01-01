module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Envelope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Change boxes for the actual extensive field at any two nested scales. -/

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

theorem full (hs : Ring ν δ c C) (hC : 0 ≤ C) (hc : 0 < c)
    (k r : ℕ) (hr : 0 < r) (hd : 0 < d) :
    ∃ K ≥ (1:ℝ), ∃ a : ℕ, ∃ γ > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q : Letters A} {n N L : ℕ} {κ ε B M : ℝ} {P : Sensor A 0 L} {D : Finset Site}
      {G : ℕ → Layers A} {f : Word A n → Direction},
      ∀ (h : Reported ν q P κ ε), ε ≤ δ → D ⊆ box (n/4) → 32 ≤ n →
      ∀ hN : n ≤ N, Homogeneous q → 1 ≤ M → 0 < B →
      (∀ i < k, Decays q (order k r) d M (G i)) →
      BoundedJet (table q h.entries_pos (box n)) k (input k r) B f → Local k f →
      let p := table q h.entries_pos (box N)
      let p' := table q h.entries_pos (box n)
      let π := (Meet.Reading.project (box_subset hN) : Word A N → Word A n)
      BoundedJet p k r (K*(1+(N:ℝ))^a*M^a*B*exp (-(γ*n)))
        (fun x => conditional p.mass (read D) (Marginal.weight G N) (f ∘ π) x -
          conditional p'.mass (read D) (Marginal.weight G n) f (π x)) := by
  obtain ⟨K,hK,j,hj⟩ := envelope k hC
  have hv : 0 < rate r c := by unfold rate; positivity
  refine ⟨K,hK,j,min (d/32) (rate r c),lt_min (by positivity) hv,?_⟩
  intro A _ _ _ q n N L κ ε B M P D G f h hε hD hn hN hh hM hB hH hf hF p p' π
  have hz : 1 ≤ (1+(N:ℝ))*M :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Nat.cast_nonneg _)) hM
  exact (bridge hs hC h hε hD hn hN hr hd hh hM hB hH hf hF le_rfl).mono
    ((hj _ hz _ hB r n d c).trans_eq (by rw [mul_pow]; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end

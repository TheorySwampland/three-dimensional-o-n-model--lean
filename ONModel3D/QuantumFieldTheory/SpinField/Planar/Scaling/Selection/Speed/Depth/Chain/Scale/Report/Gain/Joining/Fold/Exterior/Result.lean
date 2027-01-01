module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Full

/-! The exterior estimate on the joint experiment, in the form used by the transfer to the next report. -/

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

theorem result (hs : Ring ν δ c C) (hC : 0 ≤ C) (hc : 0 < c)
    (k r : ℕ) (hr : 0 < r) (hd : 0 < d) :
    ∃ K ≥ (1:ℝ), ∃ a : ℕ, ∃ γ > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q : Letters A} {n N L m : ℕ} {K₀ : Channel m A} {T : Finset Site} {κ ε B M : ℝ} {P : Sensor A 0 L} {D : Finset Site}
      {G : ℕ → Layers A} {f : Word A n → Direction},
      ∀ (h : Reported ν q P κ ε), ε ≤ δ → D ⊆ box (n/4) → 32 ≤ n →
      ∀ hN : n ≤ N, Homogeneous q → 1 ≤ M → 0 < B →
      (∀ i < k, Decays q (order k r) d M (G i)) →
      BoundedJet (table q h.entries_pos (box n)) k (input k r) B f → Local k f →
      ∀ hv : K₀.support T ⊆ box N,
      let p := attach (table q h.entries_pos (box N)) (Meet.Taylor.kernel hv)
      let p' := table q h.entries_pos (box n)
      let π := (Meet.Reading.project (box_subset hN) : Word A N → Word A n)
      BoundedJet p k r (K*(1+(N:ℝ))^a*M^a*B*exp (-(γ*n)))
        (fun x => conditional p.mass (read D ∘ Prod.fst) (Marginal.weight G N ∘ Prod.fst)
            ((f ∘ π) ∘ Prod.fst) x -
          conditional p'.mass (read D) (Marginal.weight G n) f (π x.1)) := by
  obtain ⟨K,hK,a,γ,hγ,ht⟩ := full hs hC hc k r hr hd
  refine ⟨K,hK,a,γ,hγ,?_⟩
  intro A _ _ _ q n N L m K₀ T κ ε B M P D G f h hε hD hn hN hh hM hB hH hf hF hv p p' π
  have hi : ∀ g, p.mean (g ∘ Prod.fst) = (table q h.entries_pos (box N)).mean g :=
    input_pull _ _
  rw [conditional_pull hi]
  exact (bounded_pull hi hr k _).mpr (ht h hε hD hn hN hh hM hB hH hf hF)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end

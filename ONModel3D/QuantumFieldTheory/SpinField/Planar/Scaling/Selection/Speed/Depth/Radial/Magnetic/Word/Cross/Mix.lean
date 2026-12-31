module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Reference

/-! Apply the annular bound at any valid gap of a fixed full
report, with independent center noise and all terminal reports
outside the gap disclosed through their true kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open Recovery.Layer.Band.Tree (combine extract extra glue extract_glue extra_glue glue_extract
  outer group)
open Recovery.Letter (Word)
open Meet.Separation (Outside transition)
open UniqueCFT.Report (Law)
open Critical Finset
open scoped Classical

variable {A H : Type} [Fintype A] [Fintype H] {p n N : ℕ}

open Recovery.Layer.Band (observed)
open Recovery.Layer.Band.Tree (word pair root word_measurable)
open Meet.Separation (origin history remote measurable_history measurable_remote)
open MeasureTheory ProbabilityTheory
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    {r k : ℕ} (K : Site → Word H r → Law A) (q : Measure (Site → H))

open Magnetic.Word.Ring (Panel distribution panel_sum split_transition)
open Meet.Separation (Outside)
variable {L : ℕ}

open NonGaussian StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Tagged (Visits)
open WordJet.Shield (mix)

theorem reduced_mix {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [StandardBorelSpace A]
      {j : ℕ} {K : Reference.Channel (width j) A} (hi : Meet.Mixing.Interior K)
      (z : Reference.Letters A) {η : ℝ}, η ≤ δ → Visits ν η hi z →
      ∀ (t d p n L N : ℕ), d ≤ p → 17 ≤ n → p ≤ n → ∀ (hn : n ≤ L) (hL : L ≤ N) (b : Law A),
        let P := Ring.hide b d (Recovery.Layer.Band.Tree.power (Meet.Terminal.rule hi) t)
        mix univ (reduced P z.toMeasure p hn hL) label exchange
          (4*(2*(C*(1+(n:ℝ))^2 * Real.exp (-(c*((n:ℝ)-p)))))) := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := Ring.separated hν ht
  refine ⟨δ,C,c,hδ,hC,hc,?_⟩
  intro A _ _ _ _ j K hi z η hη hv t d p n L N hd hn hp hL hN b P
  let k := combine p (Recovery.Layer.Band.Tree.extent j t)
  have he : Stress.Fixed.Gap.Report.error (pair P z.toMeasure) (word k Prod.fst)
      (remote (Recovery.Layer.Band.Tree.extent j t) n N) (word n Prod.snd) ≤ C*(1+(n:ℝ))^2 * Real.exp (-(c*((n:ℝ)-p))) := by
    refine h le_rfl hp (hL.trans hN) (Meet.Separation.relax (hv t n hn) hη) ?_
    intro i hi
    exact (ite_eq_right (fun hh => hi (Cut.box_subset hd hh))).symm
  exact extended_mix (later P hL hN) (pair P z.toMeasure) (word_measurable k measurable_fst)
    (measurable_remote _ _ _) (word_measurable n measurable_snd) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end

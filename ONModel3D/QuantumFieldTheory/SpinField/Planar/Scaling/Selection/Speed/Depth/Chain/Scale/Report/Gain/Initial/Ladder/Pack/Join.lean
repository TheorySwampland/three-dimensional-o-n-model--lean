module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Pack.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Pack.Label

/-! A fixed public label can be sampled on inactive tiles as
well. Masking, pairing and the choice of report all respect
equivalence by private randomization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open Recovery.Letter (Sensor)
open UniqueCFT.Report (Law)
open Carrier.Tier (mix)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A B C D H : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype H]
    {c : Site} {L : ℕ}

theorem Same.swap (P : Sensor A c L) (Q : Sensor B c L) :
    Same (P.pair Q) (Q.pair P) :=
  fun _ => Matching.swap _ _

theorem Same.mask {P : Sensor A c L} {Q : Sensor B c L} (h : Same P Q)
    (a : Law A) (b : Law B) (S : Set Site) : Same (masked P a S) (masked Q b S) := by
  intro i
  by_cases hi : i ∈ S
  · simp only [masked_in _ _ hi]
    exact h i
  · simp only [masked_out _ _ hi]
    exact Matching.constant _ _

theorem Same.choice [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    {P : Sensor A c L} {Q : Sensor B c L} {R : Sensor C c L} {U : Sensor D c L}
    (h : Same P Q) (h' : Same R U) (S : Set Site) : Same (mix P R S) (mix Q U S) :=
  same_mix _ _ (fun i hi => (matching_in P R hi).symm.trans (h i))
    (fun i hi => (matching_out P R hi).symm.trans (h' i))

theorem same_labelled_pair (p : Law H) (R : H → Sensor A c L) (Q : Sensor B c L) :
    Same (labelled p fun h => (R h).pair Q) ((labelled p R).pair Q) := by
  intro i
  refine Matching.of_equiv (Equiv.prodAssoc H A B).symm fun σ w => ?_
  exact (mul_assoc _ _ _).symm

theorem same_labelled_mask (p : Law H) (R : H → Sensor A c L)
    (S : Set Site) (a : Law A) (b : Law (H × A)) :
    Same (labelled p fun h => masked (R h) a S) (masked (labelled p R) b S) := by
  intro i
  by_cases hi : i ∈ S
  · refine Matching.of_equiv (Equiv.refl _) fun σ w => ?_
    rw [masked_in _ _ hi]
    exact congrArg (fun z : Law A => p.mass w.1 * z.mass w.2) (masked_in (R w.1) a hi σ)
  · have he (σ : Ω) :
        (labelled p fun h => masked (R h) a S).read σ i = p.pair a := by
      apply Law.ext
      funext w
      exact congrArg (fun z : Law A => p.mass w.1 * z.mass w.2) (masked_out (R w.1) a hi σ)
    simp_rw [he,masked_out _ _ hi]
    exact Matching.constant _ _

omit [Fintype H] in
theorem same_chosen_pair (R : H → Sensor A c L) (Q : Sensor B c L) (h : Site → H) :
    Same (chosen (fun a => (R a).pair Q) h) ((chosen R h).pair Q) :=
  fun _ => Matching.refl _

omit [Fintype H] in
theorem same_chosen_mask (R : H → Sensor A c L) (h : Site → H) (S : Set Site)
    (a : Law A) : Same (chosen (fun u => masked (R u) a S) h) (masked (chosen R h) a S) :=
  fun _ => Matching.refl _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end

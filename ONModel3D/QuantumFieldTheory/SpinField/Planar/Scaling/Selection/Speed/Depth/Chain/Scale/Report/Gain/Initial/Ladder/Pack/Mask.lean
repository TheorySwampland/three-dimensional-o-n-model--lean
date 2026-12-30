module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Pack.Same
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Mix

/-! A public mask fixes which report is active at each tile. The
inactive letters can be filled with any private laws, including zero
signal grid laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open Recovery.Letter (Sensor)
open UniqueCFT.Report (Law)
open Carrier.Tier (mix mix_in mix_out)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {c i : Site} {L : ℕ}

def masked (P : Sensor A c L) (p : Law A) (S : Set Site) : Sensor A c L where
  read σ i := if i ∈ S then P.read σ i else p
  measurable i a := by
    by_cases h : i ∈ S
    · simp only [h,ite_true]
      exact P.measurable i a
    · simp only [h,ite_false]
      exact measurable_const
  support i a σ τ he := by
    by_cases h : i ∈ S
    · simp only [h,ite_true]
      exact P.support i a he
    · simp only [h,ite_false]

theorem masked_in (P : Sensor A c L) (p : Law A) {S : Set Site} (hi : i ∈ S) (σ : Ω) :
    (masked P p S).read σ i = P.read σ i := ite_eq_left hi

theorem masked_out (P : Sensor A c L) (p : Law A) {S : Set Site} (hi : i ∉ S) (σ : Ω) :
    (masked P p S).read σ i = p := ite_eq_right hi

theorem Matching.swap (p : Ω → Law A) (q : Ω → Law B) :
    Matching (fun σ => (p σ).pair (q σ)) (fun σ => (q σ).pair (p σ)) :=
  Matching.of_equiv (Equiv.prodComm _ _) fun _ _ => mul_comm _ _

theorem Matching.noise_left (p : Ω → Law A) (b : Law B) :
    Matching p (fun σ => b.pair (p σ)) :=
  (Matching.noise p b).trans (Matching.swap _ _)

variable [Nonempty A] [Nonempty B] (P : Sensor A c L) (Q : Sensor B c L) {S : Set Site}

private def flatLaw (A : Type) [Fintype A] [Nonempty A] : Law A where
  mass _ := (Fintype.card A:ℝ)⁻¹
  positive _ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  total := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀]
    exact_mod_cast Fintype.card_ne_zero

theorem matching_in (hi : i ∈ S) :
    Matching (fun σ => P.read σ i) (fun σ => (mix P Q S).read σ i) :=
  Matching.private_draw _ (fun _ => flatLaw B) fun σ x => mix_in hi σ x

theorem matching_out (hi : i ∉ S) :
    Matching (fun σ => Q.read σ i) (fun σ => (mix P Q S).read σ i) := by
  refine (Matching.noise_left _ (flatLaw A)).trans (Matching.of_equiv (Equiv.refl _) ?_)
  exact fun σ x => (mix_out hi σ x).symm

theorem same_mix {R : Sensor C c L}
    (h₁ : ∀ i ∈ S, Matching (fun σ => R.read σ i) (fun σ => P.read σ i))
    (h₂ : ∀ i ∉ S, Matching (fun σ => R.read σ i) (fun σ => Q.read σ i)) :
    Same R (mix P Q S) := by
  intro i
  by_cases hi : i ∈ S
  · exact (h₁ i hi).trans (matching_in P Q hi)
  · exact (h₂ i hi).trans (matching_out P Q hi)

theorem mask_mix (a : Law A) (b : Law B) (S : Set Site) :
    Same ((masked P a S).pair (masked Q b Sᶜ)) (mix P Q S) := by
  refine same_mix P Q (fun i hi => ?_) (fun i hi => ?_)
  · have ho : i ∉ Sᶜ := fun hn => hn hi
    simp only [Sensor.pair,masked_in _ _ hi,masked_out _ _ ho]
    exact (Matching.noise _ b).symm
  · have ho : i ∈ Sᶜ := hi
    simp only [Sensor.pair,masked_out _ _ hi,masked_in _ _ ho]
    exact (Matching.noise_left _ a).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Draw.Rebuild
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Draw.Pair
import Mathlib.Tactic.Linarith

/-! Combining two reconstructions or grouping an array of them
preserves the zero signal identity. Grouping charges the number of
children, even when the ambient free volume is much larger. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Draw

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Equator.Window.Prediction (gap_le move_inside)
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Recovery.Layer.Match (center_gap)
open Recovery.Layer.Match.Stair (Region)
open Recovery.Layer.Band.Tree (child grouped combine width_combine)
open Recovery.Letter (Sensor)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {A B E U I J : Type} [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    [MeasurableSpace E] [MeasurableSpace U] [Fintype I] [Fintype J] {c : Site}
    {L g : ℕ} {δ ε : ℝ} {π : Measure E} [IsProbabilityMeasure π]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {P : Sensor A c L} {Q : Sensor B c L}
    {F : Site → Ω → E → I × Fin 2 → ℝ} {G : Site → Ω → U → J × Fin 2 → ℝ}

def together (F : Site → Ω → E → I × Fin 2 → ℝ) (G : Site → Ω → U → J × Fin 2 → ℝ)
    (i : Site) (σ : Ω) (e : E × U) (k : (I ⊕ J) × Fin 2) :=
  Sum.elim (fun a => F i σ e.1 (a,k.2)) (fun b => G i σ e.2 (b,k.2)) k.1

def Rebuild.pair (D : Rebuild P π F δ) (T : Rebuild Q ρ G ε) :
    Rebuild (P.pair Q) (π.prod ρ) (together F G) (δ+ε) where
  decoder i := tensor (D.decoder i) (T.decoder i)
  joint i := by
    refine Measurable.of_eval ?_
    rintro ⟨a | b,k⟩
    · exact (measurable_pi_apply (a,k)).comp ((D.joint i).comp
        (measurable_fst.prodMk measurable_snd.fst))
    · exact (measurable_pi_apply (b,k)).comp ((T.joint i).comp
        (measurable_fst.prodMk measurable_snd.snd))
  blank := D.blank.pair T.blank
  silent i := by
    have h := tensor_loss (D.decoder i) (T.decoder i) D.blank T.blank
      (F₁ := 0) measurable_const (F₂ := 0) measurable_const 0 (fun _ _ => rfl) (fun _ _ => rfl)
    rw [D.silent,T.silent,zero_add] at h
    exact le_antisymm h (loss_nonneg ..)
  bound := by
    intro μ i hμ
    have hi := D.integrable i μ
    have hj := T.integrable i μ
    refine (integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg ..) (hi.add hj)
      (.of_forall fun σ => tensor_loss (D.decoder i) (T.decoder i) (P.read σ i) (Q.read σ i)
        (D.measurable i σ) (T.measurable i σ) (together F G i σ)
        (fun _ _ => rfl) (fun _ _ => rfl))).trans ?_
    rw [integral_add' hi hj]
    exact add_le_add (D.bound hμ) (T.bound hμ)

theorem child_region {μ : ProbabilityMeasure Ω} {i : Site} (hμ : Region μ c (combine g L) i)
    (d : ↥(box g)) : Region μ c L (child g i d) := by
  refine FreeExterior.mono hμ (move_inside ?_)
  have he : center c (combine g L) i = center c L (width g • i) := by
    unfold center
    rw [width_combine,mul_smul]
  rw [he,center_gap,width_combine]
  have h := Nat.mul_le_mul_left (width L) (gap_le.mpr
    (show child g i d ∈ move (width g • i) (box g) from (mem_move _ _).mpr d.property))
  have hw : width L * width g = 2 * (width L * g) + width L := by unfold width; ring
  rw [hw]
  omega

def family (g : ℕ) (F : Site → Ω → E → I × Fin 2 → ℝ) (i : Site) (σ : Ω)
    (e : ↥(box g) → E) (k : (↥(box g) × I) × Fin 2) :=
  F (child g i k.1.1) σ (e k.1.1) (k.1.2,k.2)

private theorem family_loss (D : Rebuild P π F δ) (g : ℕ) (i : Site) (σ : Ω) :
    loss (power (fun d => D.decoder (child g i d)) (Equiv.refl _)
      (Equiv.refl (↥(box g) × I))) ((grouped P g).read σ i) (family g F i σ) ≤
      ∑ d : ↥(box g), loss (D.decoder (child g i d)) (P.read σ (child g i d)) (F (child g i d) σ) :=
  power_loss (fun d => D.decoder (child g i d)) (Equiv.refl _) (Equiv.refl (↥(box g) × I))
    (fun d => P.read σ (child g i d)) (F := fun d => F (child g i d) σ)
    fun d => D.measurable (child g i d) σ

set_option maxHeartbeats 400000 in
def Rebuild.group (D : Rebuild P π F δ) (g : ℕ) :
    Rebuild (grouped P g) (Measure.pi fun _ : ↥(box g) => π) (family g F)
      ((box g).card * δ) where
  decoder i := power (fun d => D.decoder (child g i d)) (Equiv.refl _) (Equiv.refl _)
  joint i := Measurable.of_eval fun k => (measurable_pi_apply (k.1.2,k.2)).comp
    ((D.joint (child g i k.1.1)).comp
      (measurable_fst.prodMk ((measurable_pi_apply k.1.1).comp measurable_snd)))
  blank := Law.array fun _ => D.blank
  silent i := by
    have h := power_loss (fun d => D.decoder (child g i d)) (Equiv.refl _) (Equiv.refl _)
      (fun _ => D.blank) (F := 0) fun _ => measurable_const
    simp only [Pi.zero_apply,D.silent,Finset.sum_const_zero] at h
    exact le_antisymm h (loss_nonneg ..)
  bound := by
    intro μ i hμ
    have hi (d : ↥(box g)) (_ : d ∈ Finset.univ) := D.integrable (child g i d) μ
    refine (integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg ..)
      (integrable_finsetSum _ hi) (.of_forall (family_loss D g i))).trans ?_
    rw [integral_finsetSum _ hi]
    refine (Finset.sum_le_card_nsmul _ _ δ fun d _ => D.bound (child_region hμ d)).trans_eq ?_
    rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_coe]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Draw
end

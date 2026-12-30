module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Draw.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Pack.Mask
import Mathlib.Tactic.Ring

/-! Reconstruct a table of any shape in a tile. Turning off the
signal gives a private coin, so the same decoder can be used for
every mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Draw

open MeasureTheory StatisticalMechanics
open Recovery.Letter (Sensor)
open Recovery.Letter.Channel (Decoder)
open Recovery.Letter.Quantize (Plan Partition)
open Recovery.Letter.Piece (Heights Row read table)
open Recovery.Layer.Match.Stair (Region)
open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A E I : Type} [Fintype A] [MeasurableSpace A]
  [MeasurableSpace E] [Fintype I] {c : Site} {L q r : ℕ} {δ ε m : ℝ}

structure Rebuild (P : Sensor A c L) (π : Measure E) (F : Site → Ω → E → (I × Fin 2 → ℝ)) (δ : ℝ) where
  decoder : Site → Decoder A (E × (I × Fin 2 → ℝ)) (π.prod volume)
  joint : ∀ i, Measurable (Function.uncurry (F i))
  blank : Law A
  silent : ∀ i, loss (decoder i) blank 0 = 0
  bound : ∀ {μ : ProbabilityMeasure Ω} {i : Site}, Region μ c L i →
    (∫ σ, loss (decoder i) (P.read σ i) (F i σ) ∂μ.toMeasure) ≤ δ

variable {π : Measure E} {F : Site → Ω → E → (I × Fin 2 → ℝ)} {P : Sensor A c L}
variable (D : Rebuild P π F δ)

include D in
theorem Rebuild.measurable (i : Site) (σ : Ω) : Measurable (F i σ) :=
  (D.joint i).comp measurable_prodMk_left

def Rebuild.mono (h : δ ≤ ε) : Rebuild P π F ε :=
  { D with bound := fun hμ => (D.bound hμ).trans h }

def muted (S : Set Site) (F : Site → Ω → E → (I × Fin 2 → ℝ)) (i : Site) : Ω → E → (I × Fin 2 → ℝ) :=
  if i ∈ S then F i else 0

def Rebuild.mask (S : Set Site) (hδ : 0 ≤ δ) :
    Rebuild (masked P D.blank S) π (muted S F) δ where
  decoder := D.decoder
  joint i := by
    by_cases hi : i ∈ S
    · rw [muted,ite_eq_left hi]
      exact D.joint i
    rw [muted,ite_eq_right hi]
    exact measurable_const
  blank := D.blank
  silent := D.silent
  bound := by
    intro μ i hμ
    by_cases hi : i ∈ S
    · simp only [masked_in _ _ hi,muted,hi,ite_true]
      exact D.bound hμ
    · simp only [masked_out _ _ hi,muted,hi,ite_false,Pi.zero_apply,D.silent,integral_zero]
      exact hδ

variable [MeasurableSingletonClass A] [IsProbabilityMeasure π]

theorem Rebuild.integrable (i : Site) (μ : ProbabilityMeasure Ω) :
    Integrable (fun σ => loss (D.decoder i) (P.read σ i) (F i σ)) μ.toMeasure :=
  loss_integrable _ P i (D.joint i) _

def Rebuild.change {Q : Sensor A c L}
    (h : ∀ {μ : ProbabilityMeasure Ω} {i : Site}, Region μ c L i →
      (∫ σ, Q.distance P i σ ∂μ.toMeasure) ≤ ε) : Rebuild Q π F (δ+ε) where
  decoder := D.decoder
  joint := D.joint
  blank := D.blank
  silent := D.silent
  bound := by
    intro μ i hμ
    have hi := D.integrable i μ
    have hj := (Q.distance_test P i).integrable μ.toMeasure
    refine (integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg ..) (hi.add hj)
      (.of_forall fun σ => loss_change _ _ _ (D.measurable i σ))).trans ?_
    rw [integral_add' hi hj]
    exact add_le_add (D.bound hμ) (h hμ)

theorem zero_loss (T : Partition A (I × Fin 2) π) :
    loss T.decoder (T.law (F := 0) measurable_const) 0 = 0 := by
  unfold loss
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  let u := T.mass (0 : E → (I × Fin 2 → ℝ)) (T.word x)
  have hu : 0 < u := T.mass_pos measurable_const _
  change |Recovery.Letter.Quantize.weight (0 : E → (I × Fin 2 → ℝ)) x * u⁻¹ * u -
    Recovery.Letter.Quantize.weight (0 : E → (I × Fin 2 → ℝ)) x| = 0
  rw [mul_assoc,inv_mul_cancel₀ hu.ne',mul_one,sub_self,abs_zero]

def projection (ν : ProbabilityMeasure Ω) (c : Site) (L q r : ℕ) (m : ℝ) (i : Site) (σ : Ω) :=
  table q r m (read ν c L q r i σ)

def Precise.rebuild {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {T : Plan H (volume : Measure (Heights q))} {ν : ProbabilityMeasure Ω}
    (h : Precise T ν r m δ) (c : Site) (L : ℕ) :
    Rebuild (grid T ν c L r m) volume (projection ν c L q r m) δ where
  decoder := (h.copy c L).decoder
  joint := (h.copy c L).joint
  blank := (T.partition _).law (F := 0) measurable_const
  silent _ := zero_loss (T.partition _)
  bound := (h.copy c L).bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Draw
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Mixed
import Mathlib.Tactic.Positivity

/-! Recover a stationary magnetic word and its subproducts from
one probability law, including the normalization and motion errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

open Marker MeasureTheory WordJet

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {t : Table} [Fintype t.I] [DecidableEq t.I] {x : Ω → t.Ω}
    {Y O : t.I → MeasurableSpace Ω} {f q : t.I → Ω → ℝ} {u r : t.I → ℝ}
    {J : ℕ} {α β ℓ ℓ₀ σ θ K L d Δ B δ : ℝ}

/-- All subword bounds and the ordinary stationary moment are recovered
from the same terminal record. The inputs concern raw separation tests,
fiber integrals, one-leg projections and joint annulus transport. -/
theorem restore (hready : Ready J α β σ ℓ₀ K L θ) (hl : ℓ₀ ≤ ℓ)
    (hd : 1 ≤ 2*d) (hℓ : 1 ≤ ℓ*d) (hb : 1 ≤ B) (hn : t.legs.card ≤ J)
    (hrec : Record μ t x) (hobs : Observed μ t x Y f u)
    (hraw : Ring μ Y O f 1 δ) (hδ : δ ≤ exp (-2*θ*(J:ℝ)^3))
    (hg : ∀ i, Band J (r i) α β)
    (he : ∀ i, Leg μ (f i) (q i) (u i) (r i) ℓ Δ σ K L)
    (hm : Mixed μ t.legs r Δ f q B) :
    Restored t (∫ z, word t.legs q z ∂μ) J (2*d*B) (legCost K L) (α*σ) := by
  have hw := hready.2.2 ℓ hl
  have hk : 0 ≤ 1+2*β := by have := hw.upper; positivity
  have hc := (mul_pos hw.speed hw.gap).le
  have hu (i) : 0 < √(u i) := ((he i).pair.ratio (hw.relative (hg i))).positive
  have ht := hobs.read hraw (fun i _ => hu i)
  have hr := ring (u := u) hraw
    (Real.one_le_exp_iff.mpr (mul_nonneg hk (Nat.cast_nonneg J)))
    (fun i => (he i).inverse hw (hg i))
  have hB := one_le_mul_of_one_le_of_one_le hd hb
  have hD := legCost_nonneg hw.norm hw.displacement
  have hsep := thickness hk hc hready.1 hready.2.1 hδ
  refine hrec.restore ht hr hB hD hc hn hready.1 le_rfl hsep hready.2.1
    (mul_nonneg hD (exp_pos _).le) le_rfl (fun i _ => (he i).precision hw (hg i)) ?_ ?_
  · exact fun _ hS => hm.second (zero_le_one.trans hb) hw hd hℓ
      (fun i _ => hg i) (fun i _ => he i) hS
  · exact fun _ hA i _ _ => hm.bound (zero_le_one.trans hb) hw hd hℓ
      (fun i _ => hg i) (fun i _ => he i) hA (erase_subset i _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Prices
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Formula
import UniqueCFT.Entropy.Pulse.Increment
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Transport the correction to the physical plane and recover the finite chart difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Ledger

open Set Metric Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Remote (Fees)
open scoped Pointwise ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {F E W V : Set ℂ} {q q' s y z ε : ℝ}

local notation "𝓜" => planeNet G.net

theorem scale (hs : 0 < s) :
    offset (placed M s) x Ω V W F E =
      offset M x Ω (s • V) (s • W) (s • F) (s • E) := by
  have h (A : Set ℂ) : placed M s A = M (s • A) := rfl
  simp only [offset,Terminal.change,distant,h,smul_set_inter₀ hs.ne',
    smul_set_sdiff₀ hs.ne',closure_smul₀' hs.ne']

structure Limits (M : Set ℂ → VonNeumannAlgebra H) (x : H)
    (V W F E : Set ℂ) (q : ℝ) : Prop where
  left : (chargeAt x (M (W ∩ F)) (M (W ∩ E)) (M (F \ closure W))).toReal ∈ Icc 0 q
  right : (chargeAt x (M (W \ closure E)) (M (W \ closure F))
    (M ((V \ closure W) \ closure E))).toReal ∈ Icc 0 q
  outer : distant M x V E - distant M x V F ∈ Icc 0 q

theorem limits (hx : Vacuum x) (h : Fees M x V W F E q) (hq : 0 ≤ q)
    (hi : M F ≤ M E) (he : M E ≤ M V) (hm : Approximable (M V).commutant)
    (hf : FiniteInfo x (M V).commutant (M E)) : Limits M x V W F E q := by
  have hq' {t : ℝ≥0∞} (ht : t ≤ ENNReal.ofReal q) : t.toReal ∈ Icc 0 q :=
    ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq
      (ENNReal.toReal_ofReal hq)⟩
  refine ⟨hq' h.left,hq' h.right,?_⟩
  have ha : Apart (M E) (M V).commutant := by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact he
  have ho := hq' h.outer
  rw [hf.charge_inclusion hx.unit hx.recovery hm hi ha,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hf.mutual_mono hx.unit hi))] at ho
  exact ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Ledger
end

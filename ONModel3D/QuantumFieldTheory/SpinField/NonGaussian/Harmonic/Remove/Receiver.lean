module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove.Rate

/-! Compare each contribution after a double has been opened. The auxiliary term only occurs when that site was empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove

open MeasureTheory Dipole Bridge.Arm StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Row
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {x y : ι → Site} {V : ι → ι → ℝ} {i j : ι} {U B : ℝ}

variable {p : ι → Label} {s t : Label} {u v : Site} {c d : ℝ}
variable (h : Uniform ν x y V U B) (hp : Previous ν x y U B p) (hi : (p i).Heavy)
    (hij : i ≠ j)
local notation "S" => loaded p i
local notation "Q" => pads x y p i
local notation "W" => paths V Finset.univ
local notation "T" => term ν (word x y p) Q (x i)
local notation "M" => (cost U B p * corr ν Q)

include h hp hi hij

theorem pay_one (hj : j ∉ S) (hv : v ∈ Label.minus (x j) (y j) (p j)) :
    T v ≤ (1/4)*W i j*M := by
  obtain ⟨he,ha,hc⟩ := Label.heavy_take hi (x i) (y i) h.base.charge h.base.ordinary
  obtain ⟨hf,hb,hd,hm⟩ := Label.light_give hv h.base.ordinary B
  have ht := hp.pair hij (s := (p i).reduce) (t := (p j).give) (by omega) ha hb hc hd
  have hl := opened h hij (mem_loaded.mpr (.inl rfl) : i ∈ S) hm fun hh => (hj hh).elim
  rw [show factor U B S j = 1 from ite_eq_right hj,mul_one] at hl
  exact price ht hl (price_single h.base.ordinary h.base.charge)
    (leg_nonneg h.base.free ..) (corr_nonneg h.base.free _)

theorem pay_center (hj : (p j).flip.Heavy) :
    T (x j) ≤ (1/4)*W i j*M := by
  obtain ⟨he,ha,hc⟩ := Label.heavy_take hi (x i) (y i) h.base.charge h.base.ordinary
  obtain ⟨hf,hb,hd⟩ := Label.heavy_give hj (x j) (y j) h.base.charge h.base.ordinary
  have ht := hp.pair hij (s := (p i).reduce) (t := (p j).reduce) (by omega) ha hb hc hd
  have hm : j ∈ S := mem_loaded.mpr (.inr hj)
  have hl := opened h hij (mem_loaded.mpr (.inl rfl) : i ∈ S) (v := x j) (.inl rfl) (fun _ => rfl)
  rw [show factor U B S j = B/U from ite_eq_left hm] at hl
  exact price ht hl (price_double h.base.ordinary h.base.charge)
    (leg_nonneg h.base.free ..) (corr_nonneg h.base.free _)

theorem pay_auxiliary (hj : p j = .twoNeg) :
    T (y j) ≤ 2*W i j*M := by
  obtain ⟨he,ha,hc⟩ := Label.heavy_take hi (x i) (y i) h.base.charge h.base.ordinary
  have hf : Label.atom (x j) (y j) .twoNegTip =
      Label.atom (x j) (y j) (p j) * evaluation (y j) := by
    rw [hj,Label.atom,Label.atom,mul_comm,div_eq_mul_inv]
  have hd : Label.fee U B .twoNegTip = (2*Real.sqrt U) * Label.fee U B (p j) := by
    rw [hj,Label.fee,Label.fee,mul_comm]
  have ht := hp.pair hij (s := (p i).reduce) (t := .twoNegTip)
    (by rw [hj]; change _ + 4 < _ + 3; omega) ha hf hc hd
  have hm : j ∈ S := mem_loaded.mpr (.inr (by rw [hj]; exact .inl rfl))
  exact price ht (return_tip h hij hm) (price_tip h.base.ordinary h.base.charge)
    (leg_nonneg h.base.free ..) (corr_nonneg h.base.free _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove
end

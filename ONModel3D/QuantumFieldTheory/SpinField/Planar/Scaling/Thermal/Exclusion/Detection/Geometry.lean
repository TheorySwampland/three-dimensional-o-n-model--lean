module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Band

/-! The two subannuli are measured from the detector window out to
the respective rim. A full signed crossing supplies one component
common to both subannuli. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample labels edge label_eq connected_mono signed record)
open Colour (Leg)
open Wall (Geometry active scale)
open XY.Current (internalBonds mem_internal)
open NonGaussian.Charge.Tail (radius)
open NonGaussian.NearLeg (cast_radius)

open Delete (Crossing inner_steps inner_small radius_lt)
open Delete.Bond (rim signed_along)

variable {B K n : ℕ} {e : Bool} {ω : Sample} {p : Wall.Pair} {k : Leg}

def Coherent (ω : Sample) : Prop :=
  ∀ i f, ω.2 i f = true → 0 < (ω.1 f.1).val i * (ω.1 (target f)).val i

def left (B K n : ℕ) (e : Bool) : ℝ := scale B K e * n / B + 2
def right (B K n : ℕ) (e : Bool) : ℝ := B * scale B K e * n - 2

def start (B K n : ℕ) (e side : Bool) : ℝ :=
  if side then 2 * (scale B K e * n) else left B K n e

def stop (B K n : ℕ) (e side : Bool) : ℝ :=
  if side then right B K n e else scale B K e * n / 2

abbrev Covers (B K n : ℕ) (e side : Bool) (ω : Sample) (i : Fin 2) (z : Site) :=
  Span (active B K n e) ω i (start B K n e side) (stop B K n e side) z

theorem spanning (hg : Geometry p B K n) (hs : Coherent ω) (h : Crossing B K n k ω)
    (e : Bool) :
    ∃ z : Site, signed k z ω.1 ∧ ∀ side, Covers B K n e side ω k.1 z := by
  obtain ⟨x, _, hx, hk, y, _, hy, he⟩ := h
  have htn : Ring.inner B K * n ≤ scale B K e * n ∧ scale B K e * n ≤ n := by
    have hh := ((inner_small hg).trans (radius_lt hg)).le
    cases e <;> simp [scale, hh]
  have ht := (inner_steps hg).trans htn.1
  have hb : (4 : ℝ) ≤ B := by
    have := hg.collar
    exact_mod_cast (show 4 ≤ B by omega)
  let a := scale B K e * n / B
  let b := (B : ℝ) * scale B K e * n
  let s := ⌈a + 1⌉₊
  let R := ⌊b - 1⌋₊
  have ha : 0 ≤ a := div_nonneg (by linarith only [ht]) (Nat.cast_nonneg _)
  have hm : a ≤ scale B K e * n :=
    div_le_self (by linarith only [ht]) (by linarith only [hb])
  have hM : 4 * (scale B K e * n) ≤ b := by
    dsimp only [b]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (by linarith only [ht])
  have hs₁ : a + 1 ≤ s := Nat.le_ceil _
  have hs₂ : (s : ℝ) < a + 1 + 1 := Nat.ceil_lt_add_one (by linarith only [ha])
  have hR₁ : (R : ℝ) ≤ b - 1 := Nat.floor_le (by linarith only [ht, hM])
  have hR₂ : b - 1 < (R : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsR : s < R := Nat.cast_lt.mp
    (by linarith only [ht, hm, hM, hs₂, hR₂] : (s : ℝ) < R)
  have cover (z : Site) (hz : s ≤ radius z) (hz' : radius z ≤ R) :
      z ∈ active B K n e := by
    rw [Wall.mem_active hg.size hg.fits, ← cast_radius]
    change a ≤ (radius z : ℝ) + 1 ∧ (radius z : ℝ) ≤ b + 1
    constructor
    · linarith only [hs₁, Nat.cast_le (α := ℝ) |>.mpr hz]
    · linarith only [hR₁, Nat.cast_le (α := ℝ) |>.mpr hz']
  have hx' : ‖x‖ ≤ s := hx.trans ((add_le_add
    (div_le_div_of_nonneg_right htn.1 (Nat.cast_nonneg B)) le_rfl).trans hs₁)
  have hy' : (R : ℝ) ≤ ‖y‖ := by
    have hb' : b ≤ (B : ℝ) * n := by
      dsimp only [b]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left htn.2 (Nat.cast_nonneg _)
    linarith only [hb', hy, hR₁]
  obtain ⟨u,v,hu,hv,huv,hu'⟩ := excursion hsR cover hx' hy' he
  refine ⟨u, (signed_along hs hu').mpr hk, fun side => ⟨u,v,?_,?_,rfl,huv.symm⟩⟩
  · rw [hu]
    cases side
    · change (s : ℝ) ≤ a + 2
      linarith only [hs₂]
    · change (s : ℝ) ≤ 2 * (scale B K e * n)
      linarith only [ht, hm, hs₂]
  · rw [hv]
    cases side
    · change scale B K e * n / 2 ≤ R
      linarith only [ht, hM, hR₂]
    · change b - 2 ≤ (R : ℝ)
      linarith only [hR₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end

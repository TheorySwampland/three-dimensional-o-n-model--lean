module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Bottom.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label.Bare
import Mathlib.Tactic.Positivity

/-! At the innermost tube the last site has unit price. Only a single
sample clock and the coincidence cost remain after the ordered split. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Long.Cone.Order
open Bridge.Chain.Marks (lag)
open Scaling.Record
open Contact (Annulus clock)
open Current.Twist.Row.Aperture.Chosen (ends)
open Current.Twist.Row.Aperture.Late (tube tube_seen tube_anti)
open Prediction (observedSites)
open Relative (block)
open scoped ENNReal Classical

variable {N v j t i s n d m : ℕ} {V : Annulus}

open Long.Cone.Calm (onSet cellMax crossing ballClock measurable_crossing measurable_cellMax
  measurable_ballClock crowd crowd_le measurable_crowd quota)
open Current.Twist.Row.Aperture.Chosen renaming volume → content
variable (τ : Length.Band)
local notation "ν" => XY.freeState τ


open Long.Cone.Calm (bareCoef bedRate)
open Qualification (amplitude)
open Length.Return (Active)
open Threshold (axial)
variable {A B C ε c : ℝ}


namespace Bottom

def entry (v N m n s : ℕ) (C : ℝ) :=
  (∑ b : ↥(box N), ends v b * ENNReal.ofReal 1) *
    (ENNReal.ofReal (bareCoef ν C (1/clock ν v) m n (2^(v-s))) *
      load (Clock.graph τ N) (ends v) [sample τ v N] (ends v) 1)

theorem entry_le (h : Funds τ v N m B) (hr : Adaptive.Record ν (3/2) A v)
    (hs : s+2 ≤ v) (hC : 0 < C) (n : ℕ) :
    entry τ v N m n s C ≤ ENNReal.ofReal (price m A B C * amount τ v m s n) * capital τ v := by
  have he := Clock.clock_pos τ v
  have hp := (Active.band τ).axial_nonneg (2^(v-s))
  have hh : 0 ≤ amplitude ν (2^(v-s)/4) := Real.sqrt_nonneg _
  have hb : 0 ≤ bareCoef ν C (1/clock ν v) m n (2^(v-s)) := by
    unfold bareCoef
    positivity
  have hB := h.positive
  refine (mul_le_mul' (ends_upper v N v) (mul_le_mul' le_rfl h.one)).trans ?_
  rw [← mul_assoc _ _ (capital τ v),← mul_assoc,← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (real_price τ hr hs hC hB m n)) le_rfl

end Bottom

theorem bottom {A B : ℝ} (hA : 1 ≤ A) (hB : 0 < B) {m : ℕ} (hm : Odd (m+2)) :
    ∃ (a : ℕ) (K : ℝ), 0 < K ∧ ∀ (τ : Length.Band) {v s n N : ℕ},
    Funds τ v N m B → Adaptive.Record (XY.freeState τ) (3/2) A v → a ≤ s → s+2 ≤ v →
    ∀ (V : Annulus) (i : ℕ) {ε c : ℝ}, 0 < ε → 0 < c →
      exposure τ v (strip (N := N) V v i) ≤
        ENNReal.ofReal (K * bedRate (XY.freeState τ) v m s (1/2) ε c
          ((n:ℝ)/((2:ℝ)^v)^3)) * capital τ v +
          ENNReal.ofReal c * excess τ v n (strip (N := N) V v i) := by
  obtain ⟨D,C,hD,hC,hp⟩ := Label.paired_local (m+2) hm
  let a := D+2
  have hQ := Bottom.price_nonneg hA hB hC m
  refine ⟨a,size B (Bottom.price m A B C) a,size_pos hB hQ a,?_⟩
  intro b v s n M h hr ha hs V i ε c he hc
  have h0 : (0:Site) ∈ box M := by simp [Critical.mem_box_norm]
  have hω : 0 ≤ 1 / clock (XY.freeState b) v := one_div_nonneg.mpr (Clock.clock_pos b v).le
  have hl : D*2^(v-s) + 2*2^(v-s) ≤ 2^(v-(s-a)) := by
    rw [← add_mul,show v-(s-a) = a+(v-s) by omega,pow_add]
    exact Nat.mul_le_mul_right _ (show D+2 ≤ 2^a from Nat.lt_two_pow_self.le)
  let P := strip (N := M) V v i
  have hh := Label.bottom b m hD hC h0 (q := 1) (Pool := Set.univ)
    (σ := ends v) (τ := ends v) (l := [sample b v M]) (P := P) (Ball := disk v M)
    (Pn := panel v M) (φ := standard b v M) (lam := fun _ => 1)
    (ω := 1/clock (XY.freeState b) v) (ε := ε) (ℓ := 2^(v-s)) (n := n)
    (ic' := v-(s-a)) (nc' := s-a) (o := corner v) (c := ENNReal.ofReal c)
    (fun _ => zero_le_one) (fun u _ => hp b h0 le_rfl u _) (fun _ _ _ => Set.mem_univ _)
    zero_le_one le_rfl (strip_seen V v i) (by positivity) (standard_nonneg b v M) hω
    (standard_le b v M) he (fun _ _ hy => hy.2) (disk_mem (by omega)) hl
    (fun y hy => by rw [show v-(s-a)+(s-a) = v by omega]; exact disk_val hy)
    (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
  rw [panel_ends] at hh
  change exposure b v P ≤ bill b m v M s a ε c (Bottom.entry b v M m n s C) (excess b v n P) at hh
  exact hh.trans (bill_le b h he hc hQ (Bottom.amount_nonneg b v m s n) ha (by omega)
    (Bottom.entry_le b h hr hs hC n) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end

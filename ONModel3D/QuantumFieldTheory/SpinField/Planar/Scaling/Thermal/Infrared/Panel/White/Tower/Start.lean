module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Total.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial
import Mathlib.Tactic.Positivity

/-! Fix the side length of the innermost window while moving
its center over one box. The first moment controls each position.
The spatial estimate controls their sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window
open scoped Topology
local notation "Ω" => SpinConfiguration 2

open Equator.Window.Ramp.Budget.Trial.Spatial (Scale)

variable {δ K : ℝ} {p j : ℕ}

theorem start (ht : Current.BoundedTwist) (hK : 1 ≤ K)
    (hδ : 0 < δ) (hδ' : δ < 3) (hp : 1 ≤ p) :
    ∃ U : ℝ, 0 < U ∧ ∀ {b : Length.Band} {A : Cost} {s : ℕ → ℝ} {r R n : ℕ},
      Scale s δ K → Local b A → 1 ≤ r → 2*r ≤ n → n ≤ R → First b A s K r R →
      Bound b A r n n p 0 (((box n).card:ℝ)*(s n/s r)) U K := by
  obtain ⟨L,hL,hh⟩ := Spatial.moment ht hK hδ hδ' (2*p) (by omega)
  refine ⟨L^(2*p),by positivity,?_⟩
  intro b A s r R n hs hc hr hl hn hf
  refine ⟨initial hn (hh b s hs hr (hc.control hs hr hf) hl 0),
    fun _ => s n/s r,fun _ => div_pos (hs.positive n (by omega)) (hs.positive r hr),
    ?_,?_⟩
  · simp
  intro i
  have hp := div_pos (hs.positive n (by omega)) (hs.positive r hr)
  simpa only [Nat.add_zero,Real.sq_sqrt (hc.row_nonneg _ _ _ _),Real.sq_sqrt hp.le]
    using first hf hl hn i

theorem raised (ht : Current.BoundedTwist) (hK : 1 ≤ K) (hδ : 0 < δ) (hδ' : δ < 3)
    (hp : 1 ≤ p) (hj : 2+j = 2*p) :
    ∃ V : ℝ, 0 < V ∧ ∀ {b : Length.Band} {A : Cost} {s : ℕ → ℝ} {r R n : ℕ},
      Scale s δ K → Local b A → 1 ≤ r → 2*r ≤ n → n ≤ R → First b A s K r R →
      ∃ c : ↥(box n) → ℝ, (∀ i, 0 < c i) ∧
        (∑ i, c i) ≤ ((box n).card:ℝ) * (((j:ℝ)+1)*(s n/s r)) ∧
          ∀ i, (∫ σ, Real.sqrt (row A r n (256^j*n) i σ)^(2*p)
            ∂(Spatial.reference b (256^j*n) 0).toMeasure) ≤ V * (c i)^p := by
  obtain ⟨U,hU,h⟩ := start ht hK hδ hδ' hp
  obtain ⟨_,V,_,hV,h₀⟩ := layers ht hU (zero_lt_one.trans_le hK) hj.le
  refine ⟨V,hV,?_⟩
  intro b A s r R n hs hc hr hl hn hf
  have hn₀ : 1 ≤ n := by omega
  have hb : 0 < ((box n).card:ℝ) := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨0,Critical.mem_box_norm.mpr (by simp)⟩)
  have hp' := mul_pos hb (div_pos (hs.positive n hn₀) (hs.positive r hr))
  obtain ⟨_,c,hnn,hc',hm⟩ := h₀ hc hn₀ hl hp' (h hs hc hr hl hn hf)
  refine ⟨c,hnn,hc'.trans_eq (mul_left_comm _ _ _),fun i => ?_⟩
  have hx := hm i
  rw [hj,pow_mul (Real.sqrt (c i)),Real.sq_sqrt (hnn i).le] at hx
  exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
end

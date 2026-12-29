module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay.Edge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pay short visits at two ends of the clock using a fixed dyadic
tile price. The same row pays for all tiles, including boundary tiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty

open NonGaussian Bridge Bridge.Chain Filter StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Qualification (amplitude)
open Scaling.Record.Contact (Annulus region grid grid_card clock unit)
open Thermal.Length (ends)
open Current.Twist.Row.Aperture.Saving (Cell)
open Current.Twist.Row.Aperture
open Current.Twist.Row.Aperture.Saving
open Current.Twist.Row.Aperture.Saving.Stay
open scoped ENNReal Classical

variable {N i j d : ℕ} {V : Annulus} {C τ : ℝ} {b : Length.Band}

def ShortAt (b : Length.Band) (V : Annulus) (N j d : ℕ) (C : ℝ) : Prop :=
  ∀ (E : Cell N → Cell N × Cell N → ℝ≥0∞) (τ : ℝ), 0 < τ →
    (∀ (z : Site) (U : Cell N × Cell N), (∑ x ∈ Finset.univ.filter
      (fun x : Cell N => x.val-z ∈ box (2^(j-d))), E x U) ≤
      ENNReal.ofReal (τ * clock (XY.freeState b) j) * ∑' w : List (Cell N),
        if ∃ a ∈ w, a.val-z ∈ box (2^(j-d))
          then Bridge.ordinary (Clock.graph b N) 1 U.1 U.2 w else 0) →
    (∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val ∈ region V j),
      ENNReal.ofReal (unit (XY.freeState b) j) * ∑ U ∈ Current.Twist.Row.Aperture.Saving.ends V N j x.val, E x U) ≤
        ENNReal.ofReal (C * τ * clock (XY.freeState b) j)

private theorem normalized (b : Length.Band)
    (hij : i ≤ j) (hC : 0 < C) {Z : ℝ≥0∞}
    (h : Z * ENNReal.ofReal (Qualification.amplitude (XY.freeState b) (2^i)) ≤ ENNReal.ofReal (C * Qualification.amplitude (XY.freeState b) (2^j))) :
    Z ≤ ENNReal.ofReal C := by
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr
    ((Length.Return.Active.band b).amplitude_pos (2^i))).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hC.le]
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((Length.Return.Active.band b).amplitude_antitone (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hij)) hC.le))

private theorem full (b : Length.Band) (V : Annulus) (hij : i ≤ j)
    (h : (2:ℝ)^i ≤ V.a/4 * 2^j)
    (hu : ∀ z : Site, ENNReal.ofReal (unit (XY.freeState b) j) *
      (∑ e ∈ ends (V.a/4) (V.A+V.a) j z, Delay.hit b N i z e) ≤ ENNReal.ofReal C)
    (E : Cell N → Cell N × Cell N → ℝ≥0∞) (m : ℝ≥0∞)
    (he : ∀ (z : Site) (U : Cell N × Cell N), (∑ x ∈ Finset.univ.filter
      (fun x : Cell N => x.val-z ∈ box (2^i)), E x U) ≤
      m * ∑' w : List (Cell N), if ∃ a ∈ w, a.val-z ∈ box (2^i)
        then Bridge.ordinary (Clock.graph b N) 1 U.1 U.2 w else 0) :
    (∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val ∈ region V j),
      ENNReal.ofReal (unit (XY.freeState b) j) * ∑ U ∈ Current.Twist.Row.Aperture.Saving.ends V N j x.val, E x U) ≤
      (grid (V.C+2) i j).card • (m * ENNReal.ofReal C) := by
  refine (Cover.grid_sum V hij _).trans (Finset.sum_le_card_nsmul _ _ _ fun z _ => ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_right (cube_sum b V h E m (he z)) _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (hu z) m

theorem short (h : Bounds) (V : Annulus) :
    ∀ᶠ d : ℕ in atTop, ∃ D : ℝ, 0 < D ∧ ∀ τ : Length.Band, ∀ j ≥ d,
      (2:ℝ)^j * Thermal.m τ ≤ 1 → ∀ᶠ N in atTop, ShortAt τ V N j d D := by
  have ha := pos_of_mul_pos_left (zero_lt_one.trans_le V.room) (by positivity)
  obtain ⟨F,hF,L,hu⟩ := Delay.hit_bound h (V.a/4) (V.A+V.a) (by positivity)
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (V.L+2)] with d hd hd'
  let G := (3 * (↑(V.C+2:ℕ)+1:ℝ))^3 * ((2:ℝ)^d)^3
  refine ⟨G*F,by unfold G; positivity,fun b j hj hw => ?_⟩
  have hij := Nat.sub_le j d
  have hs : (2:ℝ)^(j-d) ≤ V.a/4 * 2^j := by
    have ht : 1 ≤ V.a/4 * 2^d := by
      have hl := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hd')
        (show 0 ≤ V.a/4 by positivity)
      rw [pow_add] at hl
      linarith only [hl,V.room]
    refine (le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℝ)^(j-d)) ht).trans_eq ?_
    rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hj]
  have hcount : ((grid (V.C+2) (j-d) j).card : ℝ) ≤ G := by
    have he : (2:ℝ)^j / 2^(j-d) = 2^d := by
      rw [div_eq_mul_inv,← pow_sub₀ (2:ℝ) two_ne_zero hij,show j-(j-d) = d by omega]
    exact (grid_card (V.C+2) hij).trans_eq (by rw [he])
  filter_upwards [hu b (j-d) j (by omega) hw] with N hn E τ hτ he
  refine (full b V hij hs (fun z => normalized b hij hF (hn z)) E _ he).trans ?_
  have ht := Clock.clock_pos b j
  rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hcount
    (by positivity : 0 ≤ τ * clock (XY.freeState b) j * F)).trans_eq (by ring))

def near (x : Cell N) (R : ℝ) := Finset.univ.filter fun i : Cell N => dist i.val x.val ≤ R

def initial (b : Length.Band) (R m : ℝ) (x : Cell N) (U : Cell N × Cell N) :=
  Stay.cost (Clock.graph b N) x U (edge (near x R) (4*m) (Z (Clock.graph b N)))

theorem tile (hs : ShortAt b V N j d C) (hτ : 0 < τ) :
    (∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val ∈ Contact.region V j),
      ENNReal.ofReal (Contact.unit (XY.freeState b) j) * ∑ U ∈ Current.Twist.Row.Aperture.Saving.ends V N j x.val,
        initial b (2 * (2:ℝ)^(j-d)) (τ * Contact.clock (XY.freeState b) j) x U) ≤
      ENNReal.ofReal (8*C*τ * Contact.clock (XY.freeState b) j) := by
  rw [show 8*C*τ = C*(8*τ) by ring]
  apply hs _ _ (by positivity)
  intro z U
  let Y := Finset.univ.filter fun x : Cell N => x.val-z ∈ box (2^(j-d))
  let M := 4 * (τ * Contact.clock (XY.freeState b) j)
  have hy (x : Cell N) (hx : x ∈ Y) : dist x.val z ≤ 2^(j-d) := by
    rw [dist_eq_norm]
    simpa only [Nat.cast_pow,Nat.cast_two] using
      Critical.mem_box_norm.mp (Finset.mem_filter.mp hx).2
  have hb (x : Cell N) (hx : x ∈ Y) : Y ⊆ near x (2 * (2:ℝ)^(j-d)) := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i,?_⟩
    rw [two_mul]
    exact (dist_triangle_right ..).trans (add_le_add (hy i hi) (hy x hx))
  refine le_trans ?_ ((edge_sum (Clock.graph b N) Y U M).trans_eq ?_)
  · exact Finset.sum_le_sum fun x hx => Stay.cost_mono _ _ _ fun _ _ hq _ _ ht =>
      edge_subset _ (hb x hx) hq ht
  rw [show 2*M = 8*τ * Contact.clock (XY.freeState b) j by unfold M; ring]
  simp only [Y,Finset.mem_filter,Finset.mem_univ,true_and]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty
end

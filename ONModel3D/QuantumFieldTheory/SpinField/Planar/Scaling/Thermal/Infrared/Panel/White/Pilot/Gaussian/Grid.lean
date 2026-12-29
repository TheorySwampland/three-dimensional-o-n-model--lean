module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Pilot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Record
import Mathlib.Tactic.Positivity

/-! Stop tables on the thermal grid are tested on the same strip report.
The observation count appears only as the cardinality of the stop table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian

open MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Window
open Equator.Window.Ramp.Budget.Plan.Scale (radius radius_zero radius_mono)
open Equator.Window.Ramp.Budget.Trial.Relay (offset offset_subset cube_inside)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Gap.Report (Test)
open Report.White.Predict (Coord)
open Screen (output)
open NonGaussian (boxSum)
open scoped Real

local notation "Ω" => SpinConfiguration 2

theorem grid (ht : Current.BoundedTwist) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {b : Length.Band} {R : ℕ} {N : ℝ}
      (t : Power.Grid (XY.freeState b) R N), (R:ℝ)*m b ≤ 1 → t.Bounded →
      ∀ (s : ℝ), 0 < s → ∀ (U P : Finset Site), Disjoint P U →
      ∀ (J : Finset (Site × ℕ)), Power.Grid.Record.Separated t J →
      (∀ p ∈ J, p.2 < t.f) → (∀ p ∈ J, t.parent p.1 p.2 ⊆ U) →
      (∀ p ∈ J, neighborhood (move p.1 (box (2*t.length p.2))) ⊆ t.parent p.1 p.2) →
      ∀ (f : Ω → ℝ), Test f 1 → DependsOn f (P : Set Site) →
      let ν := XY.freeState b
      let X := boxSum ν R
      let W := Belt.table s U
      ∃ Q : Report.Gaussian.Table (Coord W) → ℝ, Test Q 1 ∧
        t.benefitAt f ∅ J ≤ 2 * (∫ σ, f σ * output X W Q σ ∂ν.toMeasure) +
          2 * (J.card : ℝ) * (t.θ * √(C*N^3/s) + 3*C*t.θ^(2*k)) := by
  obtain ⟨C,hC,h⟩ := packet_benefit ht k hk
  refine ⟨C,hC,?_⟩
  intro b R N t hm hB s hs U P hd J hJ hage hU hbox f hf hP ν X W
  let o (p : ↥J) := p.val.1
  let l (p : ↥J) := t.length p.val.2
  let D (p : ↥J) := move (o p) (box (2*l p))
  have hD (p : ↥J) : D p ⊆ t.parent p.val.1 p.val.2 :=
    (subset_neighborhood _).trans (hbox _ p.property)
  have hL (p : ↥J) : 1 ≤ l p ∧ l p ≤ R :=
    ⟨(t.start p.val.2).1.trans (t.start p.val.2).2,t.length_le (hage _ p.property)⟩
  have hsupport (p : ↥J) : offset (o p) (l p) ⊆ U :=
    ((offset_subset (o p) (l p)).trans (cube_inside (o p) (by omega))).trans
      ((hD p).trans (hU _ p.property))
  have hSep : Pairwise fun p q : ↥J => Disjoint (D p) (neighborhood (D q)) := by
    intro p q hpq
    exact (hJ p.property q.property (fun e => hpq (Subtype.ext e))).mono (hD p) (hbox _ q.property)
  have hfD (p : ↥J) : DependsOn f (D p : Set Site)ᶜ :=
    hP.mono (fun x hx hx' => Finset.disjoint_left.mp hd hx (hU _ p.property (hD p hx')))
  have hp (p : ↥J) : t.pilot p = Compare.Window.pilot b (o p) (l p) :=
    t.pilot_eq _ (hage _ p.property)
  have hh (p : ↥J) (j : Fin 2) : Test (fun σ => t.θ * Compare.Window.pilot b (o p) (l p) σ j) 1 := by
    rw [← hp p]
    exact hB p j
  obtain ⟨Q,hQ,herr⟩ := h b R hm s t.θ hs t.theta_pos.le o l U hsupport hL hSep f hf hfD hh
  refine ⟨Q,hQ,?_⟩
  change Energy.Answer.tableBenefit ν.toMeasure ∅ f (fun p : ↥J => t.pilot p) t.θ ≤ _
  rw [show (fun p : ↥J => t.pilot p) = _ from funext hp]
  rw [mul_assoc (2:ℝ) (J.card : ℝ)]
  refine herr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  let d := t.θ * √(C*N^3/s) + 3*C*t.θ^(2*k)
  have hd' : (∑ _ : ↥J, d) = (J.card : ℝ) * d := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [← hd']
  refine Finset.sum_le_sum fun p _ => add_le_add
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) t.theta_pos.le) le_rfl
  have hl : 0 < (l p : ℝ) := Nat.cast_pos.mpr (hL p).1
  have hr : (R:ℝ)/l p ≤ N := by
    rw [div_le_iff₀ hl, t.size.exact_radius, mul_comm (t.r:ℝ) N]
    have he : t.r ≤ l p :=
      ((radius_zero t.r N).ge.trans (radius_mono t.r t.size.one (t.height_nonneg p.val.2))).trans
        (t.start p.val.2).2
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) t.size.base.le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hr 3) (zero_le_one.trans hC)) hs.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian

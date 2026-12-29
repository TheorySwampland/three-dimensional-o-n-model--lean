module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Row.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Cost.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Cost.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Margin.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Length
import Mathlib.Tactic.Linarith

/-! A finite plan with a high-order miss estimate controls
the two-panel information in precisely the susceptibility units
used by the prediction step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

namespace Bridge

open StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites misses)

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]


def Avoids (β : Length.Band) (ρ : ProbabilityMeasure ι) (A : ι → Finset Site)
    (P Q : Finset Site) (N : ℝ) (m : ℕ) : Prop :=
  ∃ᶠ Λ : Finset Site in atTop, ∀ x y : ↥Λ, x.val ∈ P → y.val ∈ Q →
    (∫ ω, (misses (freeGraph (Length.in_band β.property).1.le Λ)
      (observedSites Λ (A ω)) x y).toReal ∂ρ.toMeasure) ≤
      2/N^m * twoPoint (XY.freeState β) (y.val-x.val)

def Covers (β : Length.Band) (r : ℕ) (M N : ℝ) (ρ : ProbabilityMeasure ι)
    (A : ι → Finset Site) (P Q : Finset Site) : Prop :=
  ∀ L V : Ramp.Panel, L.Fits P M → V.Fits Q M →
    let μ := XY.freeState β
    16 * (∫ ω, Residue μ (boxSum μ r) L V (A ω) ∂ρ.toMeasure) ≤ (N⁻¹)^2

private theorem history (a : Aperture.Mark.Bounds) :
    Reheat.Growth a.η a.C⁻¹ a.C := by
  intro β hb r t hr hrt hmt
  obtain ⟨hl,hu,_⟩ := a.powers β hb r t hr hrt hmt
  have ht := Length.positive (Length.in_band hb) r
  exact ⟨(le_div_iff₀ ht).mp hl,(div_le_iff₀ ht).mp hu⟩

theorem uniform (ht : Current.BoundedTwist) (d : ℕ) (hd : 1 ≤ d) :
    ∃ b : ℕ, ∀ᶠ N : ℝ in atTop, ∀ (β : Length.Band) (r R : ℕ),
      (r:ℝ) * m β ≤ 1 → 1 ≤ R → R ≤ r → (r:ℝ) ≤ N*R →
      ∀ {P Q : Finset Site}, P ⊆ Ramp.ball 0 r 2 → Q ⊆ Ramp.ball 0 r 2 →
        ∀ {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
          (ρ : ProbabilityMeasure ι) (A : ι → Finset Site), (∀ ω, Clear R P Q (A ω)) →
          Avoids β ρ A P Q N b → Covers β r (N^d) N ρ A P Q := by
  obtain ⟨α,B,_,_,_,row⟩ := Power.rows_of_current ht
  obtain ⟨a⟩ := Aperture.Mark.bounds ht
  have hp : 3/2 < 3/2+a.η := by linarith only [a.hη]
  have hp' : 3/2+a.η ≤ 2 := by linarith only [a.hη']
  obtain ⟨D,C,hD,hC,h⟩ := Cost.limit ht hp hp' a.hC
  obtain ⟨K,hK⟩ := Cost.polynomial hD hC hp hp' d
  refine ⟨(d+K+2)*11,?_⟩
  filter_upwards [hK,eventually_ge_atTop 1000,eventually_ge_atTop (2*B)] with
    N hK hn hB β r R hm hr hR hv P Q hl hq ι _ _ _ ρ A he ha L V hL hV
  have hn' : 1 ≤ N := by linarith
  have hn₀ := zero_lt_one.trans_le hn'
  let H := N^(d+K+2)
  have hh : 1000*N ≤ H :=
    (mul_le_mul_of_nonneg_right hn hn₀.le).trans
      ((sq N).symm.trans_le (pow_le_pow_right₀ hn' (by omega : 2 ≤ d+K+2)))
  have hH : N ≤ H := by linarith
  let μ := XY.freeState β
  let X := boxSum μ r
  have hμ := row β β.property r hm
  have hX : 0 < X := hμ.free.boxSum_pos _
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (hr.trans hR)
  have hM := le_self_pow₀ hn' (show d ≠ 0 by omega)
  have hW : Cost.rate D C (3/2+a.η) R (6*N^d) β ≤ H*X/(r:ℝ)^3 := by
    refine (hK β β.property R r hr hR (hv.trans
      (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg R)))).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hn' (by omega : K ≤ d+K+2)) hX.le) (by positivity)
  have hs (t : ℕ) (ht : t ≤ R) := (history a).history (inv_pos.mpr a.hC) β.property
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ht.trans hR))
      (m_nonneg (Length.in_band β.property))).trans hm)
  simp only [inv_inv] at hs
  obtain ⟨ω,_⟩ := (ae_of_all ρ.toMeasure fun _ => True.intro).exists
  have hap (x) (hx : x ∈ L.support) (y) (hy : y ∈ V.support) := (he ω).apart x (hL.1 hx) y (hV.1 hy)
  let b := fun x y : Site => 2/H^11 * twoPoint μ (y-x)
  have hz := h β β.property r R hR hs (by positivity) hL hV (hn'.trans hH)
    (by have ht := hn₀.trans_le hH; positivity) hW hap ρ A
    (fun ω x hx y hy => (he ω).avoid x (hL.1 hx) y (hV.1 hy)) b
    (ha.mono fun Λ hav x y hx hy => by
      have ha' := hav x y (hL.1 hx) (hV.1 hy)
      rw [pow_mul] at ha'
      exact ha')
  refine (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 16)).trans ?_
  refine price hn' hh hX (by positivity) (pow_le_pow_right₀ hn' (by omega : d ≤ d+K+2))
    (hr.trans hR) (hL.1.trans hl) (hV.1.trans hq) ?_
  intro x hx y hy
  exact missed hμ hr hR (hv.trans (mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg _)))
    (hB.trans hH) (hap x hx y hy)

end Bridge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
end

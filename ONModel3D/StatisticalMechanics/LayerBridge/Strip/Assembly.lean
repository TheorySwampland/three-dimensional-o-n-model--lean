module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Identification
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Joint
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Readout
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Origin

/-! Combine the product test for the observed projection with the free or
wired angular reference. The real records are integrated only after the
pointwise angular estimate, os/vector/bridge.md, lines 50–61. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram LayerChain Prism
variable {T K : Type} [AddCommGroup T] [DecidableEq T] [Fintype K]
    {p : Site →+ T} {k : Fin 3} {L w u v : ℕ} {t : K → ℤ}
open Twist (graphWeight)
variable {β : ℝ} {ρ : T → ℝ}
open Twist (average connected conditional)
variable [Fintype T]
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Charge (Disc joined joinSpin)
open Activation (Record pr)
open Separation (AngleLaw freeAngles wiredAngles rowLaw rowTest)
variable {N : ℕ+} {i j : Fin N} {E : ℝ}

variable [Nonempty K]
variable (H : Chart p k L w t) (hK : Fintype.card K ≤ 3)
    (hij : i ≠ j) (hβ : 0 ≤ β) (F : K → C(Pattern N (face k L),ℝ))
    (hf : ∀ b z, 0 ≤ F b z)

include H hK hβ hf

theorem Chart.free (U : T → Disc i j) :
    jointReading hij β p k L t F U ≤ Real.exp (error β k L w) *
      ∏ b, readSection hij p k L (w+1) (t b) (freeAngles i j β _) (F b) U := by
  have ha : 0 ≤ radii U := fun _ => Charge.discRadius_nonneg _
  have hb (x) : radii U x ≤ 1 := Amplitude.length_le (fun _ => U x) 0
  simp_rw [← read_free hij β H.origin_injective]
  exact H.upper hK hβ ha hb (fun b => continuous_observeAngle hij p (t b) (F b) U)
    (fun b _ => hf b _) (fun b => observeAngle_congr hij p (t b) (F b) U)

theorem Chart.wired (U : T → Disc i j) :
    (∏ b, readSection hij p k L w (t b) (wiredAngles hij β _) (F b) U) ≤
      Real.exp (error β k L w + error β k L w) * jointReading hij β p k L t F U := by
  have ha : 0 ≤ radii U := fun _ => Charge.discRadius_nonneg _
  have hb (x) : radii U x ≤ 1 := Amplitude.length_le (fun _ => U x) 0
  simp_rw [← read_wired hij β H.origin_injective]
  exact H.lower hK hβ ha hb (fun b => continuous_observeAngle hij p (t b) (F b) U)
    (fun b _ => hf b _) (fun b => observeAngle_congr hij p (t b) (F b) U)

theorem Chart.compare_free (h : Projects i j β p k L w t E) :
    (∫ σ, ∏ b, F b (rowAt k (face k L) (t b) σ) ∂(torusState N β p).toMeasure) ≤
      Real.exp (error β k L w + E) * ∏ b, ∫ z, F b z ∂(rowLaw (face k L)
        ((freeAngles i j β (slab k L 0 (w+1))).update hij (torusState N β p))).toMeasure := by
  let P := freeAngles i j β (slab k L 0 (w+1))
  let G (b : K) := readSection hij p k L (w+1) (t b) P (F b)
  have hG := (h G (fun b => readSection_nonneg hij p (t b) P (hf b))
    (fun b _ _ => free_congr hij β (t b) (F b))).2
  have ha := (continuous_jointReading hij β p k L t F).comp (continuous_project i j)
  have hb : Continuous (fun σ => ∏ b, G b (project i j σ)) :=
    continuous_finsetProd _ fun b _ => (G b).continuous.comp (continuous_project i j)
  have hu := integral_mono
    (ha.integrable_of_hasCompactSupport (μ := (torusLaw N β p).toMeasure) (.of_compactSpace _))
    ((hb.const_mul (Real.exp (error β k L w))).integrable_of_hasCompactSupport
      (.of_compactSpace _)) fun σ => H.free hK hij hβ F hf (project i j σ)
  rw [integral_jointReading hij, Real.exp_add, mul_assoc]
  refine hu.trans ?_
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  simpa only [G,integral_readSection,P] using hG

theorem Chart.compare_wired (h : Projects i j β p k L w t E) :
    Real.exp (-(error β k L w + error β k L w + E)) *
      (∏ b, ∫ z, F b z ∂(rowLaw (face k L)
        ((wiredAngles hij β (slab k L 0 w)).update hij (torusState N β p))).toMeasure) ≤
      ∫ σ, ∏ b, F b (rowAt k (face k L) (t b) σ) ∂(torusState N β p).toMeasure := by
  let P := wiredAngles hij β (slab k L 0 w)
  let G (b : K) := readSection hij p k L w (t b) P (F b)
  have hG := (h G (fun b => readSection_nonneg hij p (t b) P (hf b))
    (fun b _ _ => wired_congr hij β (t b) (F b))).1
  have ha := (continuous_jointReading hij β p k L t F).comp (continuous_project i j)
  have hb : Continuous (fun σ => ∏ b, G b (project i j σ)) :=
    continuous_finsetProd _ fun b _ => (G b).continuous.comp (continuous_project i j)
  have hu := integral_mono
    (hb.integrable_of_hasCompactSupport (μ := (torusLaw N β p).toMeasure) (.of_compactSpace _))
    ((ha.const_mul (Real.exp (error β k L w + error β k L w))).integrable_of_hasCompactSupport
      (.of_compactSpace _)) fun σ => H.wired hK hij hβ F hf (project i j σ)
  rw [integral_jointReading hij,neg_add,Real.exp_add,Real.exp_neg,mul_assoc,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  have hu' := hG.trans hu
  simpa only [G,P,integral_readSection,Function.comp_apply,Pi.mul_apply,integral_const_mul] using hu'

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end

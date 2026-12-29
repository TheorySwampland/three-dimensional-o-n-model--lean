module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Window.Factor
import Mathlib.Tactic.Linarith

/-! A true subrecord can be replaced on the actual thermal row.
The loss is charged before any exterior answers are fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Window

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Trial
open Plan.Scale (leg)
open Stress.Fixed.Gap.Report (Test)
open White.Energy
local notation "Ω" => SpinConfiguration 2

theorem replacement (ht : Current.BoundedTwist) (k : ℕ) (hk : Even k) (hk' : 2 ≤ k) :
    ∃ (T : ℕ) (B A M : ℝ), 2 ≤ T ∧ 1 ≤ B ∧ 0 < A ∧ 0 < M ∧
    ∀ (b : Length.Band) (o : Site) (s l d : ℕ), 1 ≤ s → s ≤ l → T*l ≤ d →
    (8:ℝ)*d*m b ≤ 1 → ∀ θ r : ℝ, 0 < θ → θ*B ≤ 1 →
    A * leg (XY.freeState b) l ≤ θ * leg (XY.freeState b) s →
    r ∈ Set.Ioc (0:ℝ) (1/2) →
    let ν := XY.freeState b
    let D := move o (box d)
    ∃ E : Ω → ℝ, Continuous E ∧
      (∫ σ, E σ ∂ν.toMeasure) ≤ M * (Relay.cost ν l d / r)^k ∧
      ∀ (μ : Measure Ω) [IsFiniteMeasure μ], Stable b D μ →
      ∀ (L C G : Finset Site), Disjoint L D → neighborhood D \ D ⊆ C →
      G ⊆ move o (box s) → ∀ f, Test f 1 → DependsOn f (D : Set Site)ᶜ →
        benefit μ (L ∪ G) f ≤
          (1-r) * (∑ y : Answer.Bit, benefit (Answer.weight μ (pilot b o l) θ y) L f) +
            r * benefit μ (L ∪ C) f + ∫ σ, E σ ∂μ := by
  obtain ⟨T₁,K,Z,hT₁,hK,hZ,hmean⟩ := Mean.approximation ht k hk (by omega)
  obtain ⟨T₂,H,_,hH,hwires⟩ := Kernel.wires ht
  obtain ⟨B,hB,hpilot⟩ := bounded ht
  have hK' := zero_lt_one.trans_le hK
  have hH' := zero_lt_one.trans_le hH
  refine ⟨max T₁ T₂,B,128*H*K,factor Z K k,hT₁.trans (le_max_left ..),hB,
    by positivity,factor_pos Z hK' k,?_⟩
  intro b o s l d hs hsl hld hm θ r hθ hθ' he hr ν D
  have hd₁ := (Nat.mul_le_mul_right l (le_max_left T₁ T₂)).trans hld
  have hd₂ := (Nat.mul_le_mul_left T₂ hsl).trans
    ((Nat.mul_le_mul_right l (le_max_right T₁ T₂)).trans hld)
  have hl := hs.trans hsl
  have hll := (Nat.mul_le_mul_right l hT₁).trans hd₁
  have hld' : l ≤ d := by omega
  have hb := Length.in_band b.property
  have hν := XY.freeState_free hb.1.le
  have hμ := inRegion_of_gibbs (free_isGibbs hν) D
  have hp := Probe.leg_pos (Length.Return.Active.band b)
  have hlm : (l:ℝ)*m b ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hld') (m_nonneg hb)).trans
      (by linarith only [hm])
  have hθ₀ := (le_mul_of_one_le_right hθ.le hB).trans hθ'
  have ht' := hpilot b o l hl hlm θ hθ hθ'
  have ht'' := bounded_response hll ht'
  let Y := move o (box l)
  let F := move o (box s)
  let v := Relay.signal b ν D Y
  let E := Relay.error b ν D Y v
  have hv : ∀ i, Continuous (fun σ => v σ i) := Relay.continuous_signal _ _ _ _
  have hE : Continuous E := Relay.continuous_error _ _ _ _ hv
  obtain ⟨hw,hw',_⟩ := hwires b o s d hs hd₂ hm
  obtain ⟨hcoeff,hv',he',hproj,hint⟩ := hmean b o l d hl hd₁ hm
  obtain ⟨ha,hsig⟩ := signal_ratio (hp s) (hp l) (hp d) hK' hθ hcoeff he
  let P := multiplier Z (cutoff Z) r k
  refine ⟨fun σ => P * E σ^k,continuous_const.mul (hE.pow _),?_,?_⟩
  · rw [integral_const_mul]
    exact price_le Z (by omega) hr hK' (Kernel.cost_pos b l d).le hint
  intro μ _ hstable L C G hL hC hG f hf hof
  have hFY : F ⊆ Y := Relay.cube_inside o hsl
  have hFD : F ⊆ D := Relay.cube_inside o (hsl.trans hld')
  have hres (i : Fin 2) : DependsOn (fun σ => θ * response b o l d σ i) (C : Set Site) :=
    (response_local b o hld' θ i).mono (Finset.coe_subset.mpr hC)
  have h₀ : 0 ≤ H * leg ν d / leg ν s := div_nonneg (mul_pos hH' (hp d)).le (hp s).le
  have hsm := mixture μ hstable (hμ F hFD).window hFD hL hC hf hof
    (continuous_response b o l d) ht'' hres hE (fun _ => Relay.loss_nonneg _ _ _) hv hv'
    ha h₀ hθ hθ₀ (zero_le_one.trans hZ) hsig he' hw (hw'.trans (by norm_num))
    (hproj F hFY) hr (cutoff_pos Z) (cutoff_small Z) k hk'
  have hsame := Sign.benefit_eq_update μ L (update_pilot b o hll)
    hstable hf hof hL ht'' ht'
  simp_rw [hsame] at hsm
  rw [integral_const_mul]
  exact (mono μ hf (Finset.union_subset_union (Finset.Subset.refl L) hG)).trans hsm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Window

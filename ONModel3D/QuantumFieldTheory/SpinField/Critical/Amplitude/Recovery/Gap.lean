module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Saturation
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Two

/-! Represent the difference in continuity/resample.md (5) by a
bilinear form. Constants cancel on the amplitude side, so the original
domination on [0,1] suffices for any continuous increasing reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Activation (Record pr continuous_pr measurable_pr)
open Replacement (Controlled)
open scoped unitInterval Topology InnerProductSpace
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin AxialComparison

variable {N : ℕ+} {i j : Fin N}

abbrev Test (D : Finset Site) := C((↥D → I),ℝ)

variable {D : Finset Site} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {H : C(Record i j,ℝ)} {F : Test D}

theorem integrable_weighted (β : ℝ) (U : Record i j) (F : Test D) :
    Integrable (fun t => F (scaled U t) * aligned β D (length U) t) (prior D) := by
  have hc := (continuous_scaled i j D).curry_right (x := U)
  simp only [Function.uncurry_apply_pair] at hc
  have ha : Continuous (aligned β D (length U)) :=
    continuous_density β D (length U) (length U) 0
  exact ((F.continuous.comp hc).mul ha).integrable_of_hasCompactSupport (.of_compactSpace _)

def forecast (i j : Fin N) (β : ℝ) (D : Finset Site) : Test D →ₗ[ℝ] C(Record i j,ℝ) where
  toFun F := ⟨prediction β D F,continuous_prediction i j β F.continuous⟩
  map_add' F G := by
    ext U
    simp only [ContinuousMap.add_apply,ContinuousMap.coe_mk,prediction,mean,
      Function.comp_apply,add_mul]
    rw [integral_add (integrable_weighted β U F) (integrable_weighted β U G),add_div]
  map_smul' c F := by
    ext U
    simp only [ContinuousMap.smul_apply,ContinuousMap.coe_mk,prediction,mean,
      Function.comp_apply,RingHom.id_apply,smul_eq_mul,mul_assoc,integral_const_mul,mul_div_assoc]

theorem forecast_one (i j : Fin N) (β : ℝ) (D : Finset Site) :
    forecast i j β D 1 = 1 := by
  ext U
  change prediction β D 1 U = 1
  have hp : 0 < ∫ t, aligned β D (length U) t ∂prior D :=
    positive_integral amplitudePrior (continuous_density _ _ _ _ _) (density_pos _ _ _ _ _)
  simp only [prediction,mean,Function.comp_apply,Pi.one_apply,one_mul,div_self hp.ne']

def pull (i j : Fin N) : C(Record i j,ℝ) →L[ℝ] C(SpinConfiguration N,ℝ) :=
  ContinuousMap.compCLM ℝ ℝ ⟨_,continuous_pr i j⟩

def actual (i : Fin N) (D : Finset Site) : Test D →L[ℝ] C(SpinConfiguration N,ℝ) :=
  ContinuousMap.compCLM ℝ ℝ ⟨_,continuous_window D i⟩

def gap (i j : Fin N) (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (D : Finset Site) :
    C(Record i j,ℝ) →ₗ[ℝ] Test D →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun H F => testIntegral ν.toMeasure
    (pull i j H * (pull i j (forecast i j β D F) - actual i D F)))
    (fun _ _ _ => by rw [map_add,add_mul,map_add])
    (fun _ _ _ => by rw [map_smul,smul_mul_assoc,map_smul])
    (fun _ _ _ => by rw [map_add,map_add,map_add,add_sub_add_comm,mul_add,map_add])
    (fun _ _ _ => by rw [map_smul,map_smul,map_smul,← smul_sub,mul_smul_comm,map_smul])

theorem gap_eq (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (H : C(Record i j,ℝ)) (F : Test D) :
    gap i j β ν D H F =
      (∫ τ, H (pr i j τ) * prediction β D F (pr i j τ) ∂ν.toMeasure) -
        ∫ τ, H (pr i j τ) * F (window D i τ) ∂ν.toMeasure := by
  change testIntegral ν.toMeasure
    (pull i j H * (pull i j (forecast i j β D F) - actual i D F)) = _
  rw [mul_sub,map_sub]
  rfl

theorem gap_one (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (D : Finset Site)
    (H : C(Record i j,ℝ)) : gap i j β ν D H 1 = 0 := by
  change testIntegral ν.toMeasure
    (pull i j H * (pull i j (forecast i j β D 1) - actual i D 1)) = 0
  rw [forecast_one,show pull i j 1 = actual i D 1 from rfl,sub_self,mul_zero,map_zero]

theorem gap_nonneg (h : i ≠ j) (hb : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (hν : Controlled β ν) (hh : ∀ U, 0 ≤ H U) (hf : Monotone F) :
    0 ≤ gap i j β ν D H F := by
  let L := 2*‖F‖+1
  have hL : 0 < L := by unfold L; positivity
  let G : Test D := L⁻¹ • (F + ‖F‖ • (1 : Test D))
  have he (t) : G t = (F t + ‖F‖) / L := by
    simp only [G,ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.one_apply,
      smul_eq_mul,mul_one,div_eq_inv_mul]
  have hG : Monotone G := by
    intro u v huv
    rw [he,he]
    exact div_le_div_of_nonneg_right (add_le_add (hf huv) le_rfl) hL.le
  have h0 (t) : 0 ≤ G t := by
    rw [he]
    have ht := F.norm_coe_le_norm t
    rw [Real.norm_eq_abs] at ht
    exact div_nonneg (by linarith [(abs_le.mp ht).1]) hL.le
  have h1 (t) : G t ≤ 1 := by
    rw [he,div_le_iff₀ hL]
    have ht := F.norm_coe_le_norm t
    rw [Real.norm_eq_abs] at ht
    unfold L
    linarith [(abs_le.mp ht).2]
  have hd : 0 ≤ gap i j β ν D H G := by
    rw [gap_eq]
    exact sub_nonneg.mpr (dominated h hb hm hν hh G.continuous hG h0 h1)
  rw [show G = _ from rfl,map_smul,map_add,map_smul,gap_one,smul_zero,add_zero,smul_eq_mul] at hd
  exact nonneg_of_mul_nonneg_right hd (inv_pos.mpr hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery
end

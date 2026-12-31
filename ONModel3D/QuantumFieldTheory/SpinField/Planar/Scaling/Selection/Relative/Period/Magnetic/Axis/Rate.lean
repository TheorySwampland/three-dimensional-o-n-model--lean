module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Power.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Equation

/-! Scaling of a magnetic column is a scalar real rate plus a nilpotent logarithmic rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis

open Selection.Return.Local Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "b" => (width m:ℝ)




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Ward (Flux flow twist)
attribute [local instance] jetGroup jetSpace jetComplete

section Scalar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem flow_add_rate (c : ℝ) (T : E →L[ℝ] E) (s : ℝ) :
    flow (c • 1 + T) s = Real.exp (s*c) • flow T s := by
  have h : Commute (algebraMap ℝ (E →L[ℝ] E) (s*c)) (s • T) := Algebra.commutes _ _
  rw [flow,flow,smul_add,smul_smul,← Algebra.algebraMap_eq_smul_one,
    NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h
      ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _),
    ← NormedSpace.algebraMap_exp_comm_of_mem_ball (s*c)
      ((NormedSpace.expSeries_radius_eq_top ℝ ℝ).symm ▸ edist_lt_top _ _),
    ← Algebra.smul_def,Real.exp_eq_exp_ℝ]

theorem twist_add_rate (c : ℝ) (U : E →L[ℝ] E) (V : F →L[ℝ] F) (L : E →L[ℝ] F) (s : ℝ) :
    twist (c • 1+U) (c • 1+V) L s = twist U V L s := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [UniqueCFT.Rigidity.Ward.twist_apply,UniqueCFT.Rigidity.Ward.twist_apply,
    flow_add_rate,flow_add_rate,smul_apply,smul_apply,map_smul,map_smul,smul_smul,
    ← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_smul]

theorem flux_sub_rate {c : ℝ} {U S : E →L[ℝ] E} {J : ℝ → E →L[ℝ] E}
    (h : Flux (c • 1+U) J S) : Flux U J S := by
  refine ⟨fun s t x => ?_,h.derivative⟩
  rw [h.add,twist_add_rate]

end Scalar

variable {a M} {n : ℕ} (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    (t : MvPowerSeries (Fin r) ℝ)

def scalarAction (x : Jet ℂ n) : (Fin 2 → Jet ℂ n) →L[ℝ] (Fin 2 → Jet ℂ n) :=
  ContinuousLinearMap.pi fun i =>
    (LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ x)).comp (ContinuousLinearMap.proj i)

theorem scalar_apply (x : Jet ℂ n) (u : Fin 2 → Jet ℂ n) (j : Fin 2) :
    scalarAction x u j = x * u j := rfl

def weight := Pair.jetRead a M φ (a.eval M (Short.Power.offset t b Δ))

def spinRate : (Fin 2 → Jet ℂ n) →L[ℝ] (Fin 2 → Jet ℂ n) :=
  (3-Δ) • 1 + scalarAction (weight φ t)

theorem weight_nil (ht : constantCoeff t = b^(-Δ)) : (weight φ t)^(n+1) = 0 := by
  have h : Jet.constant ℂ n (weight φ t) = 0 := by
    change Jet.constant ℂ n (φ (a.eval M (Short.Power.offset t b Δ))).val = _
    rw [Letter.Period.constant_project a.experiment.zero,Pair.residue_eval,
      Short.Power.offset_zero t b (Smooth.base_one v) ht,Complex.ofReal_zero]
  have h' := pow_dvd_pow_of_dvd (Jet.constant_dvd.mp h) (n+1)
  rwa [Jet.t_nil,zero_dvd_iff] at h'

theorem scalar_pow (x : Jet ℂ n) (k : ℕ) (u : Fin 2 → Jet ℂ n) :
    (scalarAction x ^ k) u = x^k • u := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ k ih =>
    rw [pow_succ' (scalarAction x),mul_apply_eq_comp,ih,pow_succ' x,mul_smul]
    rfl

theorem weight_action_nil (ht : constantCoeff t = b^(-Δ)) :
    scalarAction (weight φ t)^(n+1) = 0 := by
  refine ContinuousLinearMap.ext fun c => ?_
  rw [scalar_pow,weight_nil φ t ht]
  exact funext fun j => zero_mul (c j)

theorem spin_flow (ht : constantCoeff t = b^(-Δ)) (s₀ : ℝ) (u : Fin 2 → Jet ℂ n) :
    flow (spinRate φ t) s₀ u = Real.exp (3*s₀) •
      (Pair.jetRead a M φ (a.eval M (Short.Power.character t b (Real.exp (-s₀)))) • u) := by
  let Φ := (Pair.jetRead a M φ).comp (a.eval M)
  have hs : Φ (Short.Power.character t b (Real.exp (-s₀))) = Real.exp (-s₀*Δ) •
      ∑ i ∈ Finset.range (n+1), ((i.factorial:ℝ)⁻¹*s₀^i) • (weight φ t)^i :=
    Short.Power.character_exp t Φ b (Smooth.base_one v) ht (weight_nil φ t ht) s₀
  change _ = Real.exp (3*s₀) • (Φ _ • u)
  rw [spinRate,flow_add_rate,UniqueCFT.Rigidity.Ward.flow_polynomial (weight_action_nil φ t ht),
    smul_apply,_root_.sum_apply,hs]
  funext j
  simp only [Pi.smul_apply,Finset.sum_apply,_root_.smul_apply,scalar_pow]
  change _ = Real.exp (3*s₀) • ((Real.exp (-s₀*Δ) • _) * u j)
  rw [smul_mul_assoc,smul_smul,← Real.exp_add,
    show 3*s₀ + -s₀*Δ = s₀*(3-Δ) by ring,sum_mul]
  refine congrArg (Real.exp (s₀*(3-Δ)) • ·) (sum_congr rfl fun i _ => ?_)
  rw [smul_mul_assoc]
  rfl

variable (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))

theorem spin_project (c : Fin 2 → Jet ℂ (n+1)) :
    columnProject 2 n (spinRate ψ t c) =
      spinRate (lower a M ψ) t (columnProject 2 n c) := by
  simp only [spinRate,add_apply,smul_apply,one_apply_eq_self,map_add,map_smul]
  congr 1
  funext i
  exact map_mul (Jet.project n) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Rate

/-! The constant real part of the magnetic rate cancels out of the one-leg connection equation. -/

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
open UniqueCFT.Rigidity.Ward (Flux flow twist logRadius)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n : ℕ} {t : MvPowerSeries (Fin r) ℝ}
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    (ht : constantCoeff t = (width m : ℝ)^(-Δ))

include ht

theorem block_flow (c : Fin 2 → Jet ℂ n) :
    flow (spinRate φ t) (Real.log b) c =
      (b^(3:ℝ)) • (Pair.jetRead a M φ (a.eval M t) • c) := by
  have hb := Smooth.base_one v
  have hb₀ := zero_lt_one.trans hb
  have ht₀ : 0 < constantCoeff t := by
    rw [ht]
    exact Real.rpow_pos_of_pos hb₀ _
  rw [spin_flow φ t ht,Real.exp_neg,Real.exp_log hb₀,Short.Power.inverse_radix t b hb ht₀,
    Real.rpow_def_of_pos hb₀,mul_comm (3:ℝ)]

theorem inverse_flow (c : Fin 2 → Jet ℂ n) :
    flow (spinRate φ t) (-Real.log b) c =
      (b^(3:ℝ))⁻¹ • (Pair.jetRead a M φ (a.eval M t⁻¹) • c) := by
  have hb := zero_lt_one.trans (Smooth.base_one v)
  have h₀ : constantCoeff t ≠ 0 := by
    rw [ht]
    exact (Real.rpow_pos_of_pos hb _).ne'
  let y := (b^(3:ℝ))⁻¹ • (Pair.jetRead a M φ (a.eval M t⁻¹) • c)
  have h : flow (spinRate φ t) (Real.log b) y = c := by
    rw [block_flow φ ht]
    dsimp only [y]
    rw [smul_comm _ ((b^(3:ℝ))⁻¹),smul_smul,mul_inv_cancel₀ (Real.rpow_pos_of_pos hb _).ne',
      one_smul]
    funext j
    change Pair.jetRead a M φ (a.eval M t) * (Pair.jetRead a M φ (a.eval M t⁻¹) * c j) = _
    rw [← mul_assoc,← map_mul,← map_mul,MvPowerSeries.mul_inv_cancel t h₀,map_one,map_one,one_mul]
  exact (congrArg (flow (spinRate φ t) (-Real.log b)) h.symm).trans
    (UniqueCFT.Rigidity.Ward.flow_cancel _ _ _)

variable (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))

theorem slope_step (γ : Jet ℂ n) (c : Fin 2 → Jet ℂ (n+1)) :
    twist (spinRate ψ t) (spinRate (lower a M ψ) t)
      (columnDot 2 n + (scalarAction γ).comp (columnProject 2 n)) (-Real.log b) c =
        columnDot 2 n c + scalarAction γ (columnProject 2 n c) +
          scalarAction (motion ψ t γ 1 - γ) (columnProject 2 n c) := by
  let T := Pair.jetRead a M (lower a M ψ) (a.eval M t)
  let U := Pair.jetRead a M (lower a M ψ) (a.eval M t⁻¹)
  let U' := Pair.jetRead a M ψ (a.eval M t⁻¹)
  have hb := zero_lt_one.trans (Smooth.base_one v)
  have h₀ : constantCoeff t ≠ 0 := by
    rw [ht]
    exact (Real.rpow_pos_of_pos hb _).ne'
  have hi : T * U = 1 := by
    dsimp only [T,U]
    rw [← map_mul,← map_mul,MvPowerSeries.mul_inv_cancel t h₀,map_one,map_one]
  rw [UniqueCFT.Rigidity.Ward.twist_apply,neg_neg,block_flow _ ht,inverse_flow _ ht,
    map_smul,smul_comm _ ((b^(3:ℝ))⁻¹),smul_smul,mul_inv_cancel₀ (Real.rpow_pos_of_pos hb _).ne',one_smul]
  funext j
  change T * (Jet.dot n (U' * c j) + γ * Jet.project n (U' * c j)) =
    Jet.dot n (c j) + γ * Jet.project n (c j) + (motion ψ t γ 1 - γ) * Jet.project n (c j)
  rw [Jet.dot_mul,map_mul,motion,pow_one,pow_one]
  change T * (Jet.dot n U' * Jet.project n (c j) + U * Jet.dot n (c j) +
      γ * (U * Jet.project n (c j))) =
    Jet.dot n (c j) + γ * Jet.project n (c j) + (γ + T * Jet.dot n U' - γ) * Jet.project n (c j)
  linear_combination (Jet.dot n (c j) + γ * Jet.project n (c j)) * hi

set_option maxHeartbeats 600000 in
theorem spin_commutes {γ : Jet ℂ n} {J : ℝ → (Fin 2 → Jet ℂ n) →L[ℝ] (Fin 2 → Jet ℂ n)}
    {F : (Fin 2 → Jet ℂ n) →L[ℝ] (Fin 2 → Jet ℂ n)} (hJ : Flux (spinRate (lower a M ψ) t) J F)
    (h₁ : J (logRadius b⁻¹ 1) = scalarAction (motion ψ t γ 1 - γ))
    (c : Fin 2 → Jet ℂ (n+1)) :
    let Q₀ := columnDot 2 n + (scalarAction γ).comp (columnProject 2 n)
    Q₀ (spinRate ψ t c) = spinRate (lower a M ψ) t (Q₀ c) + F (columnProject 2 n c) := by
  intro Q₀
  have hl : logRadius b⁻¹ 1 = -Real.log b := by rw [logRadius,Nat.cast_one,one_mul,Real.log_inv]
  have hτ : logRadius b⁻¹ 1 ≠ 0 := by
    rw [hl]
    exact neg_ne_zero.mpr (Real.log_pos (Smooth.base_one v)).ne'
  have hp (x : Fin 2 → Jet ℂ (n+1)) :
      columnProject 2 n (scalarAction (weight ψ t) x) =
        scalarAction (weight (lower a M ψ) t) (columnProject 2 n x) := by
    funext i
    exact map_mul (Jet.project n) _ _
  have h := (UniqueCFT.Rigidity.Ward.leg_equation (δ := columnDot 2 n)
      (Γ := scalarAction γ) hτ ⟨_,weight_action_nil ψ t ht⟩
      ⟨_,weight_action_nil (lower a M ψ) t ht⟩ hp (flux_sub_rate hJ) (fun x => by
        rw [h₁,hl,← twist_add_rate (3-Δ)]
        exact slope_step ht ψ γ x)).1 c
  have hq : Q₀ (scalarAction (weight ψ t) c) =
      scalarAction (weight (lower a M ψ) t) (Q₀ c) + F (columnProject 2 n c) := by
    simp only [Q₀,add_apply,ContinuousLinearMap.comp_apply,hp,map_add]
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  change Q₀ ((3-Δ) • c + scalarAction (weight ψ t) c) =
    (3-Δ) • Q₀ c + scalarAction (weight (lower a M ψ) t) (Q₀ c) + _
  rw [map_add,map_smul,hq]
  exact (add_assoc _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis
end

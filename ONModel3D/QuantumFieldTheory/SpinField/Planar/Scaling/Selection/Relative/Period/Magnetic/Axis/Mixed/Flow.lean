module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Leg

/-! The neutral and magnetic fluxes determine one connection on the mixed column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed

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
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Ward (Flux flow twist logRadius flow_intertwine twist_apply)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n : ℕ}

section Sum

variable (U : (Fin r → Jet ℂ n) →L[ℝ] Fin r → Jet ℂ n)
    (V : (Fin 2 → Jet ℂ n) →L[ℝ] Fin 2 → Jet ℂ n)

theorem left_flow (t : ℝ) (x : (Fin r ⊕ Fin 2) → Jet ℂ n) :
    left r n (flow (both U V) t x) = flow U t (left r n x) :=
  flow_intertwine (left_both U V) t x

theorem right_flow (t : ℝ) (x : (Fin r ⊕ Fin 2) → Jet ℂ n) :
    right r n (flow (both U V) t x) = flow V t (right r n x) :=
  flow_intertwine (right_both U V) t x

theorem pad_flow (t : ℝ) (x : Fin r → Jet ℂ n) :
    pad r n (flow U t x) = flow (both U V) t (pad r n x) :=
  flow_intertwine (fun z => (both_pad U V z).symm) t x

theorem spin_flow (t : ℝ) (x : Fin 2 → Jet ℂ n) :
    spin r n (flow V t x) = flow (both U V) t (spin r n x) :=
  flow_intertwine (fun z => (both_spin U V z).symm) t x

variable {U V}

theorem flux {J : ℝ → (Fin r → Jet ℂ n) →L[ℝ] Fin r → Jet ℂ n}
    {L : ℝ → (Fin 2 → Jet ℂ n) →L[ℝ] Fin 2 → Jet ℂ n}
    {S₀ : (Fin r → Jet ℂ n) →L[ℝ] Fin r → Jet ℂ n}
    {S₁ : (Fin 2 → Jet ℂ n) →L[ℝ] Fin 2 → Jet ℂ n}
    (hJ : Flux U J S₀) (hL : Flux V L S₁) :
    Flux (both U V) (fun s => both (J s) (L s)) (both S₀ S₁) := by
  constructor
  · intro s t x
    apply parts
    · rw [map_add,twist_apply,left_both,left_both,left_flow,left_both,left_flow,hJ.add,twist_apply]
    · rw [map_add,twist_apply,right_both,right_both,right_flow,right_both,right_flow,hL.add,twist_apply]
  intro x
  exact ((pad r n).hasFDerivAt.comp_hasDerivAt 0 (hJ.derivative (left r n x))).add
    ((spin r n).hasFDerivAt.comp_hasDerivAt 0 (hL.derivative (right r n x)))

end Sum

theorem block_matrix (γ : Fin r → Fin r → Jet ℂ n) (δ : Jet ℂ n) :
    matrix (block γ δ) = both (columnMatrix γ) (scalarAction δ) := by
  refine ContinuousLinearMap.ext fun x => parts (funext fun j => ?_) (funext fun j => ?_)
  · rw [left_both,columnMatrix_apply]
    change matrix (block γ δ) x (.inl j) = _
    rw [matrix_apply,Fintype.sum_sum_type]
    simp only [block,zero_mul,sum_const_zero,add_zero]
    rfl
  rw [right_both,scalar_apply]
  change matrix (block γ δ) x (.inr j) = _
  rw [matrix_apply,Fintype.sum_sum_type]
  simp only [block,zero_mul,sum_const_zero,zero_add,ite_mul,sum_ite_eq,mem_univ,ite_true]
  rfl

theorem flux_matrix (γ γ' : Fin r → Fin r → Jet ℂ n) (δ δ' : Jet ℂ n) :
    both (columnMatrix (fun j i => γ' j i - γ j i)) (scalarAction (δ' - δ)) =
      matrix fun j i => block γ' δ' j i - block γ δ j i := by
  rw [← block_matrix]
  refine congrArg matrix (funext fun j => funext fun i => ?_)
  cases j <;> cases i <;> simp only [block,sub_self]
  split <;> simp

theorem left_project (c : (Fin r ⊕ Fin 2) → Jet ℂ (n+1)) :
    left r n (project r n c) = columnProject r n (left r (n+1) c) := rfl

theorem right_project (c : (Fin r ⊕ Fin 2) → Jet ℂ (n+1)) :
    right r n (project r n c) = columnProject 2 n (right r (n+1) c) := rfl

theorem left_connection (γ : Fin r → Fin r → Jet ℂ n) (δ : Jet ℂ n)
    (c : (Fin r ⊕ Fin 2) → Jet ℂ (n+1)) :
    left r n (connection (block γ δ) c) = columnSlope r n γ (left r (n+1) c) := by
  rw [connection,add_apply,ContinuousLinearMap.comp_apply,map_add,block_matrix,left_both]
  rfl

theorem right_connection (γ : Fin r → Fin r → Jet ℂ n) (δ : Jet ℂ n)
    (c : (Fin r ⊕ Fin 2) → Jet ℂ (n+1)) :
    right r n (connection (block γ δ) c) =
      (columnDot 2 n + (scalarAction δ).comp (columnProject 2 n)) (right r (n+1) c) := by
  rw [connection,add_apply,ContinuousLinearMap.comp_apply,map_add,block_matrix,right_both]
  rfl

variable {a M} (w : Letter.Period.Neutral s) {t : MvPowerSeries (Fin r) ℝ}
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))

def generator (t : R) (φ : B →ₐ[ℝ] RealJet n) :=
  both (rate a M w φ) (spinRate φ t)

theorem generator_project (t : R) (c : (Fin r ⊕ Fin 2) → Jet ℂ (n+1)) :
    project r n (generator w t ψ c) = generator w t (lower a M ψ) (project r n c) := by
  apply parts
  · rw [generator,generator,left_project,left_both,left_both,left_project,rate_project]
  rw [generator,generator,right_project,right_both,right_both,right_project,spin_project]

theorem commutes (ht : constantCoeff t = b^(-Δ))
    {J : ℝ → (Fin r → Jet ℂ n) →L[ℝ] Fin r → Jet ℂ n}
    {L : ℝ → (Fin 2 → Jet ℂ n) →L[ℝ] Fin 2 → Jet ℂ n}
    {S₀ : (Fin r → Jet ℂ n) →L[ℝ] Fin r → Jet ℂ n}
    {S₁ : (Fin 2 → Jet ℂ n) →L[ℝ] Fin 2 → Jet ℂ n}
    {γ : Fin r → Fin r → Jet ℂ n} {δ : Jet ℂ n}
    (hJ : Flux (rate a M w (lower a M ψ)) J S₀) (hL : Flux (spinRate (lower a M ψ) t) L S₁)
    (h₀ : J (logRadius b⁻¹ 1) = columnMatrix fun j i => slotMatrix w ψ γ 1 j i-γ j i)
    (h₁ : L (logRadius b⁻¹ 1) = scalarAction (motion ψ t δ 1 - δ))
    (c : (Fin r ⊕ Fin 2) → Jet ℂ (n+1)) :
    connection (block γ δ) (generator w t ψ c) =
      generator w t (lower a M ψ) (connection (block γ δ) c) + both S₀ S₁ (project r n c) := by
  unfold generator
  apply parts
  · rw [left_connection,left_both,map_add,left_both,left_both,left_connection,left_project]
    exact leg_commutes hJ h₀ _
  rw [right_connection,right_both,map_add,right_both,right_both,right_connection,right_project]
  exact spin_commutes ht ψ hL h₁ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Energy.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform diagonal and off-diagonal bounds for a standardized
probe. Approximate unit variance is required only in the full state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Energy

open MeasureTheory StatisticalMechanics PhaseDiagram Filter LayerBridge.Surface
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior cube_inside)
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar (localLaw)
open Stress.Fixed.Construction.Signal (variance)
open NonGaussian (betaChi)
local notation "Ω" => SpinConfiguration 2

def fluctuation (x : Site) (l : ℕ) (w : Site → ℝ) (j : Fin 2) (σ : Ω) :=
  reading x l w j σ ^ 2 - 1

theorem continuous_fluctuation (x : Site) (l : ℕ) (w : Site → ℝ) (j : Fin 2) :
    Continuous (fluctuation x l w j) :=
  ((continuous_reading x l w j).pow 2).sub continuous_const

theorem fluctuation_support (x : Site) (l : ℕ) (w : Site → ℝ) (j : Fin 2)
    {u : ℕ} (hu : 1 ≤ u) :
    DependsOn (fluctuation x l w j) (move x (box (u*l)) : Set Site) := by
  intro σ τ h
  exact congrArg (fun z => z^2-1) (reading_support x l w j fun i hi =>
    h i (cube_inside x (Nat.le_mul_of_pos_left _ hu) hi))

variable {ν : State} {α C K A B ε : ℝ}

theorem estimate (r : Rates ν K A B) (g : Growth ν α C) (ht : Current.BoundedTwist)
    (V : ℝ) (he : 0 < ε) :
    ∀ᶠ u : ℕ in atTop, ∀ {π : State} {x : Site} {l : ℕ} {w : Site → ℝ} {j : Fin 2},
    1 ≤ l → FreeExterior π (move x (box (128*(u*l)))) →
    variance ν (box l) w ≤ V →
    ((∫ σ, reading x l w j σ ^ 2 ∂ν.toMeasure) - 1)^2 ≤ ε/6 →
    Updates betaChi (move x (box (u*l))) π ∧
    (∫ σ, fluctuation x l w j σ ^ 2 ∂π.toMeasure) ≤ 2*bound V + 2 ∧
    (∫ σ, wall betaChi (move x (box (u*l))) (fluctuation x l w j) σ ^ 2 ∂π.toMeasure) ≤ ε := by
  have hv := bound_pos V
  let e := ε/(72*bound V)
  have hp : 0 < e := by unfold e; positivity
  filter_upwards [uniform r g ht hp,eventually_ge_atTop 1] with u hu h₁ π x l w j hl hπ hw hz
  have hπ' := hu hl hπ
  have hν' := hu (x := x) hl (.full g.free _)
  have h₂ := Nat.le_mul_of_pos_left l h₁
  have hh : move x (box l) ⊆ move x (box (128*(u*l))) := cube_inside x (by omega)
  have hμ : FreeExterior (localLaw x (u*l)) (move x (box l)) := .finite hh XY.aligned
  have hS := reading_size g.free hμ (hπ.mono hh) hw j
  have hT := reading_size g.free hμ (.full g.free _) hw j
  have hf : Continuous (fun σ => reading x l w j σ ^ 2) := (continuous_reading x l w j).pow 2
  have hs : DependsOn (fun σ => reading x l w j σ ^ 2) (move x (box l) : Set Site) :=
    fun _ _ h => congrArg (· ^ 2) (reading_support x l w j h)
  refine ⟨hπ'.outer,hS.center hf,(hπ'.center hν' hf hs (reading_even _ _ _ _) hS hT 1).trans ?_⟩
  have he' : 36 * e * bound V = ε/2 := by unfold e; field_simp; norm_num
  linarith only [he',hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Energy
end

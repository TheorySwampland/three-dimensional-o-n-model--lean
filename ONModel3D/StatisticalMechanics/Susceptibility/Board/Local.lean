module

public import ONModel3D.StatisticalMechanics.Susceptibility.Board.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.RotorOrder

/-! Conditional angle readings are continuous, local and nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Board

open Finset MeasureTheory Filter PhaseDiagram
open FixedCenter.Large
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h t : ℝ} {k r R : ℕ}

variable {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {J α : E → ℝ}

open QuantumFieldTheory.SpinField.OrderedPhase.Radial

theorem continuous_polar (u v : E → V) (i j : Fin N) (J : E → ℝ) (x y : V) :
    Continuous (polar u v i j J x y) := by
  have hc (z : V) : Continuous fun σ : V → Spin N => Plane.radius i j (σ z) :=
    (Plane.continuous_radius _ _).comp (continuous_apply z)
  refine ((hc x).mul (hc y)).mul (Plane.continuous_bracket
    (F := fun _ z => XY.re (z x / z y)) ?_)
  exact XY.continuous_re.comp (((continuous_apply x).comp continuous_snd).div'
    ((continuous_apply y).comp continuous_snd))

theorem polar_nonneg (u v : E → V) (i j : Fin N) (hJ : ∀ e, 0 ≤ J e) (x y : V)
    (σ : V → Spin N) : 0 ≤ polar u v i j J x y σ := by
  apply mul_nonneg (mul_nonneg (Plane.radius_nonneg _) (Plane.radius_nonneg _))
  have h := rotorExpectation_nonneg (Plane.charge u v)
    (A := Plane.coupling i j u v J 0 σ)
    (Plane.coupling_nonneg u v hJ (fun _ => le_rfl) σ) (XY.evaluation x / XY.evaluation y)
  simp only [rotorExpectation,XY.realTest,ContinuousMap.coe_mk,mul_one] at h
  exact h

variable [DecidableEq V]

theorem Patch.nonneg (P : Patch u v α R) (hJ : ∀ e, 0 ≤ J e) (i j : Fin N)
    (σ : V → Spin N) : 0 ≤ P.read i j J σ :=
  polar_nonneg u v i j (fun e => by unfold restrict; split; exact hJ e; exact le_rfl) _ _ σ

theorem Patch.depends (P : Patch u v α R) (i j : Fin N) (J : E → ℝ) :
    DependsOn (P.read i j J) (↑P.sites) := by
  intro σ τ h
  have he : Plane.coupling i j u v (restrict u v J P.sites) 0 σ =
      Plane.coupling i j u v (restrict u v J P.sites) 0 τ := by
    funext e
    cases e with
    | inl e =>
      simp only [Plane.coupling, Sum.elim_inl, restrict]
      split_ifs with ht
      · rw [h _ ht.1,h _ ht.2]
      rw [zero_mul,zero_mul]
    | inr y => simp [Plane.coupling]
  simp only [Patch.read,polar,h _ P.hx,h _ P.hy,Plane.bracket,he]

theorem continuous_value (β : ℝ) (i j : Fin N) (P : Piece k R) :
    Continuous (value β i j P) := continuous_polar _ _ _ _ _ _ _

theorem depends_value (β : ℝ) (i j : Fin N) (P : Piece k R) :
    DependsOn (value β i j P) (↑P.sites) := P.depends _ _ _

theorem value_nonneg (hβ : 0 ≤ β) (i j : Fin N) (P : Piece k R) (σ : DyadicTorus k → Spin N) :
    0 ≤ value β i j P σ := P.nonneg (fun _ => hβ) i j σ

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Board
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Ray.Energy
import Mathlib.Tactic.FinCases

/-! # Radial coefficients of a rotating family of primaries -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet

open Filter Tier Grading QFTInfra.Foundation
open Tier.Ward (Velocity)
open scoped ContDiff InnerProductSpace Topology Classical

variable {W H : Type} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]


variable {F : Section W H} {A : Action W} {δ d : ℝ} {x : W} {z : Point 2}
    {m j : ℕ} {D : W → Prop}

/-- A rotation-invariant family of primaries of fixed energy and spin. -/
structure Family (A : Action W) (δ d : ℝ) (m : ℕ) (F : Section W H)
    (D : W → Prop) : Prop where
  law : A.Law
  balance : Balanced A δ F
  primary : ∀ {x}, D x → A.Primary d x
  spin : ∀ {x}, D x → A.Spin m x
  rotate : ∀ {x}, D x → ∀ i j, D (A.M i j x)

theorem Family.axis (h : Family A δ d m F D) (hx : D x) (i : Fin 3) : D (A.T i x) := by
  fin_cases i
  · exact h.rotate hx 1 2
  · exact h.rotate hx 2 0
  · exact h.rotate hx 0 1

abbrev states (F : Section W H) (A : Action W) (δ : ℝ) :=
  Ray.Limit (onRange F A δ) (inc F)

def charges (F : Section W H) (A : Action W) (δ : ℝ) :=
  Ray.action (onRange F A δ) (inc F)

theorem Family.charge_law (h : Family A δ d m F D) : (charges F A δ).Law :=
  Ray.action_law (h.balance.law h.law) h.balance.radial _

theorem Family.radial (h : Family A δ d m F D) :
    (charges F A δ).Radial (pairing (states F A δ)) :=
  Ray.radial (h.balance.law h.law) h.balance.radial _

/-- At this order of scaling the insertion and all descendants converge. -/
def Ready (F : Section W H) (A : Action W) (δ : ℝ) (D : W → Prop) (j : ℕ) : Prop :=
  ∀ ⦃x z⦄, D x → radius z = 1 →
    stream F j x z ∈ Ray.trajectories (onRange F A δ) (inc F)

def Ready.path (q : Ready F A δ D j) (hx : D x) (hz : radius z = 1) :
    Ray.Path (onRange F A δ) (inc F) := ⟨_,q hx hz⟩

def Ready.value (q : Ready F A δ D j) (hx : D x) (hz : radius z = 1) : states F A δ :=
  Ray.last _ _ (q.path hx hz)

theorem Ready.tendsto (q : Ready F A δ D j) (hx : D x) (hz : radius z = 1) :
    Tendsto (fun t : ℝ => t^j • F.val x (t • z)) (𝓝[>] 0) (𝓝 (q.value hx hz).val) :=
  Ray.tendsto_last (q.path hx hz)

theorem Ready.eigen (q : Ready F A δ D j) (h : Family A δ d m F D)
    (hx : D x) (hz : radius z = 1) :
    (charges F A δ).D (q.value hx hz) = (d+δ-j) • q.value hx hz :=
  Ray.eigen (u := q.path hx hz) (h.balance.law h.law) h.balance.radial
    (h.balance.orbit h.law (h.primary hx) j hz)

def gram (F : Section W H) (x : W) (z : Point 2) (t : ℝ) : ℝ :=
  ⟪F.val x (t • z),F.val x ((1/2 : ℝ) • z)⟫_ℝ

theorem Family.ready [CompleteSpace H] (h : Family A δ d m F D)
    (hp : ∀ ⦃x z⦄, D x → radius z = 1 →
      ∃ a, Tendsto (fun t => t^j * gram F x z t) (𝓝[>] 0) (𝓝 a)) :
    Ready F A δ D j := by
  intro x z hx hz
  obtain ⟨a,ha⟩ := hp hx hz
  refine (h.balance.orbit h.law (h.primary hx) j hz).all
    (h.balance.law h.law) h.balance.radial (a := (1/2:ℝ)^j*a) ?_
  simp only [stream,real_inner_smul_right,real_inner_smul_left]
  exact ha.const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet
end

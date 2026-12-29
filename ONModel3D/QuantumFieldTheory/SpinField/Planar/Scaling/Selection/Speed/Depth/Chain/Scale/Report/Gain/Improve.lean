module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Descend through finitely many high moments. The input moment
and window are chosen before the spatial exponent at every step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Filter Real Reference
open Residue.Sheet (Point)
open Meet (PositiveScale window)
open scoped Topology

variable {l : Filter ℕ} {w : ℕ → ℝ} {m k a : ℕ} {L κ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} {K : Channel b A} {u : Letters A} {p q : ℕ → ℤ → Letters A}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Detector A X}

variable {τ σ B : ℝ}

def near (p q : ℕ → ℤ → Letters A) (a : ℕ) (C : ℝ) (s : Test w L) : Prop :=
  ∀ j : ℤ, (j.natAbs:ℝ) ≤ C * (1 - log s.2) →
    strong 2 a p q s.1.1 (s.1.2.val+j) ≤ √s.2

def controls (D : Detector A X) (p q : ℕ → ℤ → Letters A)
    (k a : ℕ) (σ B : ℝ) (s : Test w L) : Prop :=
  ∀ j : ℤ, (j.natAbs:ℝ) ≤ B * (1 - log (price D p q s)) →
    strong k a p q s.1.1 (s.1.2.val+j) ≤ price D p q s ^ σ

/-- The initial power is common to all finite moment orders. -/
def Initial (l : Filter ℕ) (w : ℕ → ℝ) (m : ℕ) (p q : ℕ → ℤ → Letters A) (τ : ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ B > (0:ℝ), ∀ a : ℕ, 4 ≤ a → ∃ C > (0:ℝ), ∀ L : ℝ,
    ∀ᶠ s in sample l w m L, near p q a C s →
      ∀ j : ℤ, (j.natAbs:ℝ) ≤ B * (1 - log s.2) →
        strong k 4 p q s.1.1 (s.1.2.val+j) ≤ s.2 ^ τ

/-- One local increase in precision, measured about the same
detector in both estimates. -/
def Improve (l : Filter ℕ) (w : ℕ → ℝ) (m : ℕ) (D : Detector A X)
    (p q : ℕ → ℤ → Letters A) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ B > (0:ℝ), ∀ σ ∈ Set.Ioc (0:ℝ) (3/4), ∀ γ > (0:ℝ),
    ∃ k' : ℕ, 2 ≤ k' ∧ ∃ B' > (0:ℝ), ∀ a' : ℕ, 4 ≤ a' → ∃ a : ℕ, 4 ≤ a ∧
      ∀ L : ℝ, ∀ N : ℕ, ∀ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in sample l w m L,
        controls D p q k' a' σ B' s →
        let x := ‖signal D p q s‖
        let d := price D p q s ^ σ
        (∀ j : ℤ, (j.natAbs:ℝ) ≤ B * (1 - log (price D p q s)) →
          strong k a p q s.1.1 (s.1.2.val+j) ≤
            C * exp (γ*j.natAbs) * (x + d ^ (3/2:ℝ))) ∧
        ∀ t : ℤ, t.natAbs ≤ N →
          ‖gap D p q s.1.1 (s.1.2.val+t) - signal D p q s‖ ≤ ε*x + C*d^(3/2:ℝ)

/-- The required spatial output is chosen before the initial
spatial exponent and the input window. -/
def Reaches (l : Filter ℕ) (w : ℕ → ℝ) (m : ℕ) (D : Detector A X)
    (p q : ℕ → ℤ → Letters A) (σ : ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ B > (0:ℝ), ∃ a : ℕ, 4 ≤ a ∧
    ∀ a₀ : ℕ, 4 ≤ a₀ → ∃ C > (0:ℝ), ∀ L : ℝ, ∀ᶠ s in sample l w m L,
      near p q a₀ C s → controls D p q k a σ B s

theorem Improve.raise (h : Improve l w m D p q)
    (hp : Track l w K u p κ) (hq : Track l w K u q κ) (hw : PositiveScale l w)
    (hs : 0 < σ) (hs' : σ ≤ 3/4)
    (hinput : Reaches l w m D p q (3*σ/4)) :
    Reaches l w m D p q σ := by
  intro k hk B hB
  obtain ⟨γ,hγ,hpow⟩ := power hs hs' hB
  obtain ⟨k',hk',B',hB',hout⟩ := h k hk B hB (3*σ/4)
    ⟨by positivity,by linarith only [hs']⟩ γ hγ
  obtain ⟨a',ha',h₁⟩ := hinput k' hk' B' hB'
  obtain ⟨a,ha,h₂⟩ := hout a' ha'
  refine ⟨a,ha,?_⟩
  intro a₀ ha₀
  obtain ⟨C,hC,hwindow⟩ := h₁ a₀ ha₀
  refine ⟨C,hC,?_⟩
  intro L
  obtain ⟨R,hR,hr⟩ := h₂ L 0 1 one_pos
  obtain ⟨δ,hδ,hsmall⟩ := hpow R hR
  have hD := price_scale hp hq hw D m L
  filter_upwards [hwindow L,hr,hD.pos,hD.zero.eventually_le_const hδ]
    with s hi hu hd hd' hnear j hj
  have hstep := (hu (hi hnear)).1 j hj
  exact hstep.trans (hsmall _ _ _ hd hd' (le_add_of_nonneg_right (sq_nonneg s.2)) hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end

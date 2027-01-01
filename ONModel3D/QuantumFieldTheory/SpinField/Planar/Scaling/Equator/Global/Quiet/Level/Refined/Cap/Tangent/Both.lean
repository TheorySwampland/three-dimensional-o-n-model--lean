module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Tangent.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Front
import Mathlib.Tactic.Linarith

/-! A common domain for the actual head and its opposite, including linear combinations of smooth perturbations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Tangent


open Filter MeasureTheory Set Real Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Corner.Mix (Admissible Together)
open Cap.Local (Ladder response)
open Cap.Window (head front rear)
open Read.Mix (direction norm_direction)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x y z w Ω : H} {P Q R B : VonNeumannAlgebra H} {t s b i o : ℝ}
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {c : ℂ}

local notation "Rate" => Corner.Approx.Rate

local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s
local notation "I" => W (ball c i)
local notation "D" => W (ball c b)
local notation "O" => W (ball c o)
variable {κ δ : ℝ}

def Both (P R : VonNeumannAlgebra H) (x Ω : H) : Prop :=
  Rate R x Ω ∧ Rate P.commutant x Ω

theorem Both.vacuum (P R : VonNeumannAlgebra H) (hΩ : ‖Ω‖ = 1) : Both P R Ω Ω :=
  ⟨Tangent.vacuum hΩ _,Tangent.vacuum hΩ _⟩

theorem Both.add (h : Both P R x Ω) (g : Both P R y Ω) : Both P R (x+y) Ω :=
  ⟨Tangent.add h.1 g.1,Tangent.add h.2 g.2⟩

theorem Both.sub (h : Both P R x Ω) (g : Both P R y Ω) : Both P R (x-y) Ω :=
  ⟨Tangent.sub h.1 g.1,Tangent.sub h.2 g.2⟩

theorem Both.smul (h : Both P R x Ω) (a : ℂ) : Both P R (a • x) Ω :=
  ⟨Tangent.smul h.1 a,Tangent.smul h.2 a⟩

theorem measured (h : Form.Measured P Q.commutant x) (hi : P ≤ Q) :
    Form.Measured Q.commutant P.commutant.commutant x := by
  rw [VonNeumannAlgebra.commutant_commutant]
  intro hx
  exact FiniteInfo.swap (h hx) (norm_direction hx) (show Apart P Q.commutant by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]; exact hi)

variable [TopologicalSpace.SeparableSpace H]

theorem Both.ready (h : Both I O x G.vacuum) (m : Refined.Surface.State G y s)
    (hr : Read.Dyadic.Regional G) (hΩ : ‖G.vacuum‖ = 1) (p : Pair W κ c b δ i o) :
    Local.Ready I D O x G.vacuum ∧ Local.Ready (O).commutant (D).commutant (I).commutant x G.vacuum := by
  obtain ⟨l,h₀⟩ := Local.ladder m p
  have l' := l.dual (UniqueCFT.Entropy.PulseWord.Algebra.vacuum hΩ) h₀
  have hi := (h.1.ready l.hull hΩ).1
  have ho := (h.2.ready l'.hull hΩ).1
  have ha := finite m.net m.circles hr m.scale p.cuts.pos p.cuts.lower (mono h.1 l.last)
  have hb := finite m.net m.circles hr m.scale p.target.positive p.cuts.upper h.1
  have hc := finite m.net m.circles hr m.scale p.cuts.pos (p.cuts.lower.trans p.cuts.upper) h.1
  exact ⟨⟨⟨hi.mono hΩ l.last,ha⟩,⟨hi,hb⟩,⟨hi,hc⟩⟩,
    ⟨⟨ho.mono hΩ l'.last,measured hb l.last⟩,⟨ho,measured ha l.first⟩,
      ⟨ho,measured hc (l.first.trans l.last)⟩⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Tangent
end

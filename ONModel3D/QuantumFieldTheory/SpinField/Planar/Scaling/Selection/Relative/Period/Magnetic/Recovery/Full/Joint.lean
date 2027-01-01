module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Geometric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Slice

/-! Observe the second component of the actual joint response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Reference Module MvPowerSeries Network
open Network.Flow (Wide Family)
open Network.Flow.Slot (Mass)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open Magnetic.Germ (sample)
open scoped Classical

variable {κ A E : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r c : ℕ} {K : Channel c A} {b : Basis (Fin r) ℝ E}
    {P : Pattern A → MvPowerSeries (Fin r) ℝ} {q : Letters A}
    {G : Fin r → MvPowerSeries (Fin r) ℝ}
    {F : Network.Flow.Frame κ} {o : F.Tables} {η : Wide} {u : ℝ}
    {X : Family → MvPowerSeries (Fin r) ℝ}
    {a : StationaryCoordinates K b P q G}

open Flow.Joint (Space base right)
open Magnetic.Print (scaled)

variable {τ : Type} {H : Flow.Frame τ} {p : H.Tables}
    {Y : Family → MvPowerSeries (Fin r) ℝ}
    {g : Letter.Pattern A → Table.Map H.Tone → ℝ}

def ByChart (F : Flow.Frame κ) (H : Flow.Frame τ) (o : F.Tables) (p : H.Tables)
    (u : ℝ) (Z : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (V : (Space F H → ℝ) → Separated.Quotient Z M) : Prop :=
  ∃ x : (Fin r → ℝ) → Space F H, AnalyticAt ℝ x 0 ∧ x 0 = base F H o p u ∧
    ∀ f, AnalyticAt ℝ f (base F H o p u) → V f = sample Z M (f ∘ x)

theorem joint_read {M : ℕ}
    (V : (Space F H → ℝ) → Separated.Quotient a.drift M)
    (hv : ByChart F H o p η.val a.drift M V)
    (hc : ∀ i, V (Table.eval i) =
      reduce a.drift M (Sum.elim (scaled F X η.val) (scaled H Y η.val) i))
    (hg : Cylinder.Sampled a p Y η g)
    (ha : ∀ t, AnalyticAt ℝ (g t) (H.slice p η.width))
    (t : Letter.Pattern A) :
    V (g t ∘ right) = reduce a.drift M (subst a.inverse (P t)) := by
  obtain ⟨x,hx,h₀,he⟩ := hv
  have hr : right (base F H o p η.val) = H.slice p η.width := Flow.Joint.right_pair _
  have hy : (right ∘ x) 0 = H.slice p η.width := by rw [Function.comp_apply,h₀,hr]
  rw [he _ ((ha t).comp_of_eq (right.analyticAt _) hr)]
  refine hg M (right ∘ x) ((right.analyticAt _).comp hx) hy ?_ t
  intro i
  have hi := hc (.inr i)
  rw [he _ ((Table.eval _).analyticAt _)] at hi
  simp only [Function.comp_def,Flow.Joint.right_apply]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end

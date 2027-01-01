module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Family

/-! Read the registered observations on the first component at the narrower joint width. -/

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

open Flow.Joint (Space base left)
open Magnetic.Print (scaled)

variable {τ : Type} {H : Flow.Frame τ} {p : H.Tables}
    {Y : Family → MvPowerSeries (Fin r) ℝ}
    {g : Letter.Pattern A → Table.Map H.Tone → ℝ}


variable {β : Wide} {W : Family → ℝ}
    (hs : Network.Flow.Steady F.cost F.period_pos o W) (hw : β.val ≤ η.val)

include hs hw in
theorem Registered.first (h : Registered a o X η)
    (p : H.Tables) (Y : Family → MvPowerSeries (Fin r) ℝ)
    (V : ∀ M, (Space F H → ℝ) → Separated.Quotient a.drift M)
    (hv : ∀ M, ByChart F H o p β.val a.drift M (V M))
    (hc : ∀ M i, V M (Table.eval i) =
      reduce a.drift M (Sum.elim (scaled F X β.val) (scaled H Y β.val) i)) :
    ∃ f : Letter.Pattern A → Space F H → ℝ,
      ∃ L ≥ (0:ℝ), ∃ B : Letter.Pattern A → ℝ, (∀ i, 0 ≤ B i) ∧
        (∀ i, Strip.Geometric (f i) (base F H o p β.val) L (B i)) ∧
        ∀ M i, V M (f i) = reduce a.drift M (subst a.inverse (P i)) := by
  obtain ⟨g,hg,L,hL,B,hB,hg'⟩ := h
  let R : Space F H →L[ℝ] Table.Map F.Tone := (F.widen β.val η.val).comp left
  have h₀ : R (base F H o p β.val) = F.slice o η.width := by
    rw [show R (base F H o p β.val) = F.widen β.val η.val (F.slice o β.width) from
      congrArg (F.widen β.val η.val) (Flow.Joint.left_pair (F.slice o β.width,H.slice p β.width)),F.slice_widen hs β η hw]
  refine ⟨fun i => g i ∘ R,L*‖R‖,mul_nonneg hL (norm_nonneg _),B,hB,
    fun i => geometric_pull R h₀ (hg' i),?_⟩
  intro M i
  obtain ⟨x,hx,hx₀,he⟩ := hv M
  rw [he _ ((hg' i).analytic.comp_of_eq (R.analyticAt _) h₀)]
  have hh : ∀ j, sample a.drift M (fun z => (left ∘ x) z j) =
      reduce a.drift M (scaled F X β.val j) := by
    intro j
    have hi := hc M (.inl j)
    rw [he _ ((Table.eval _).analyticAt _)] at hi
    simp only [Function.comp_def,Flow.Joint.left_apply]
    exact hi
  exact hg M (R ∘ x) ((R.analyticAt _).comp hx) (by rw [Function.comp_apply,hx₀,h₀])
    (Flow.Joint.Arc.larger ((left.analyticAt _).comp hx) hw hh) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end

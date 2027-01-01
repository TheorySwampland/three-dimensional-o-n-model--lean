module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Survey.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Cut.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Small

/-! Realize one moving density for every requested accuracy, choosing the exterior cost first and keeping the original signed word expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Survey

open Finset Filter Real Reference Meet
open Meet.Taylor (table)
open Shift.Scale (panel)
open Recovery.Letter (Word)
open Actual.Jet (Fields Laws)
open Meet.Reading (positive)
open WordJet
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q : ℕ → ℕ → Letters A} {κ : ℝ} {hκ : 0 < κ} {hq : ∀ s i, Lower (q s i) κ}
    {Y : Fields X q} {R S : ℕ → ℕ} {F : Laws A X S} {k B r : ℕ}
    {l g : Filter ℕ} {a w J : ℕ → ℝ}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Selection.Speed.Depth.Radial.Magnetic.Word.Arm (Sampling)
open Meet.Trajectory (layer Growth)
open Meet.Resolvent (Sequence)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Marginal

variable [Nonempty A]
    {N m : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {r₀ : ℝ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {hh : ∀ s i, Homogeneous (q s i)} {hs : ∀ s, N ≤ S s}
    {sol : Jet.Solvers q S X}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ)))}
    (b : Jet.Series g R β hc hκ hq hh D hN hs u sol r₀ Y F)


open Shift.Scale (radius factor)
open Actual.Update (Layers)

omit [Nonempty A] in
theorem transport {p p' : Letters A} {hp : ∀ S x, 0 < entries p S x}
    (hp' : ∀ S x, 0 < entries p' S x) (he : p = p')
    {n : ℕ} {H : ℕ → Layers A} {C E : ℝ} (h : Cut.Fits p hp k N n H C E) :
    Cut.Fits p' hp' k N n H C E := by
  subst p'
  exact h

variable (B₀ : Reading.Tests A E) (t₀ : Meet.Posterior.Base ℕ X (E →L[ℝ] ℝ))
local notation "U" => B₀.cylinders.words t₀ T

include b in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem assemble {p : ℕ → ℤ → Letters A}
    (hp : ∀ s i V y, 0 < entries (p s i) V y)
    (hw : Horizon.Wide g l w J a R S)
    (ht : Growth l (fun s => layer (T s)))
    (hm : ∀ B : ℕ, ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
      i.natAbs ≤ Meet.Weight.actual w J s → q (move i s) (R (move i s)) = p s i)
    (hz : BaseRow l (Meet.Weight.actual w J) p U)
    (hd : Integrability.Whole l a (Meet.Weight.actual w J) p U)
    (hsm : Center.Small l a (Meet.Weight.actual w J) p hp U (Field.actual hκ hq R Y u T)) :
    Word.Survey.Ancestor l a (Meet.Weight.actual w J) p U := by
  intro k B hB
  obtain ⟨D₀,hD,hcut⟩ := Cut.result b hw.active ht hw.positive hw.common hw.sub k B hB
  obtain ⟨L,hL,M,hM,hdens⟩ := density hw.active hp hz hd k B hD.le
  obtain ⟨C,hC,hcharge⟩ := charge hw.active hM k B
  refine ⟨C,hC,?_⟩
  intro m
  obtain ⟨P,hP⟩ := precision hw.active hL m
  unfold BaseRow at hz
  filter_upwards [hm B,hz,hsm k B hB P,hcut P,hdens,hcharge,hP]
    with s hm hz hsm hcut hdens hcharge hP i hi h₁ h₂ x hx N' n
  have h := transport (hp s i) (hm i hi h₁) (hcut i hi h₁ x hx)
  obtain ⟨hU,hV⟩ := hdens.2 i hi h₁ h₂ x hx
  have hc := restore h hU (hsm i hi h₁ h₂ x hx)
  let V := Cut.term (Field.actual hκ hq R Y u T k s i x) N' n
  have he : CenteredTests (p s i) (U i) s x k N' (a s^m) V := by
    intro j hj f hf
    exact (hc j hj f hf).trans hP
  obtain ⟨W,hW,hpr⟩ := obtain_density B₀ t₀ T (i := i) (hp s i _)
    (fun y => hz i h₁ h₂ _ y x) h.1 h.2.1 hcharge.1 hcharge.2.1 hcharge.2.2
    hV (fun y => (h.2.2.1 y).trans hdens.1) he
  exact ⟨W,V,hW,hpr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Survey
end

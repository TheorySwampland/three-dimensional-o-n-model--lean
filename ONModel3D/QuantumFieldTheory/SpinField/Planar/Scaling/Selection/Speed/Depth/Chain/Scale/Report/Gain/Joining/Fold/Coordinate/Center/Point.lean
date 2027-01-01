module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Real

/-! Identify a sampled centered coefficient and its original training panel at one moving position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

open Finset Filter Real Reference Meet
open Meet.Weight (actual)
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
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ)))}
    (b : Jet.Series g R β hc hκ hq hh D hN hs u sol r₀ Y F)

omit [Nonempty A] [NormedSpace ℝ X] in
theorem rebase {z : Letters A} (hz : ∀ S y, 0 < entries z S y)
    {s n : ℕ} {δ : ℝ} {x : X} (he : q s (R s) = z)
    (h : At hκ hq R Y F s n k r δ) (hn : n ≤ S s) (hx : ‖x‖ ≤ 1) :
    Ticket z hz n (Advance.panel_read hκ hq F s x (R s) hn)
      (fun i => Field.tableAt hκ hq R Y s i x) k r δ := by
  subst z
  exact h hn x hx

def sampled (T : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ))))
    (s k : ℕ) (z : ℤ) (x : X) :=
  curve k (Window.direction T (fun _ => z) s) x

include b in
set_option maxHeartbeats 1500000 in
theorem at_point {s n : ℕ} {z : ℤ} {x : X} {p : Letters A}
    {U : Reference.Expansion ℕ A X} {L δ ε : ℝ}
    (hp : ∀ V y, 0 < entries p V y)
    (he : q (move z s) (R (move z s)) = p)
    (hn : n ≤ S (move z s))
    (hl : Signed U s x k (fun t => Advance.panel_read hκ hq F (move z s)
      (sampled T s k z x t) (R (move z s)) hn))
    (ht : ∀ i ≤ k, At hκ hq R Y F (move z s) n i r δ)
    (hu : ∀ j : ℕ, j ≤ k^2 → ‖sampled T s k z x (contraction L*j)‖ ≤ 1)
    (hL : 0 ≤ L) (hc₀ : fee k * δ ≤ contraction L ^ k * ε) :
    Shift.Centered p hp U s k x n (Field.actual hκ hq R Y u T k s z x) r ε :=
  dilated (γ := sampled T s k z x)
    (Y := fun t i => Field.tableAt hκ hq R Y (move z s) i (sampled T s k z x t))
    hl (Field.real_link b T k s z x n) (Real.exp_pos _) (small hL)
    (fun i hi j hj => rebase hp he (ht i hi) hn (hu j hj)) hc₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end

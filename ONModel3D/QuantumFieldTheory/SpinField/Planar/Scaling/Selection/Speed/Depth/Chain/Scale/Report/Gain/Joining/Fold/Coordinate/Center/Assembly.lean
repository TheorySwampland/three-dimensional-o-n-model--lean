module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Relative

/-! Put the original and transformed panel bounds on a single exponential window. -/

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

def Links (l : Filter ℕ) (a : ℕ → ℝ) (N : ℕ → ℕ)
    (U : ℤ → Reference.Expansion ℕ A X) (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (R : ℕ → ℕ) (F : Laws A X S)
    (T : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ)))) :=
  ∀ k B : ℕ, ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
    i.natAbs ≤ N s → (i+1).natAbs ≤ N s → ∀ {n : ℕ}, ∀ hn : n ≤ S (move i s), ∀ x : X,
    Signed (U i) s x k (fun t => Advance.panel_read hκ hq F (move i s)
      (sampled T s k i x t) (R (move i s)) hn)

include b in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem assemble {p : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X}
    (hp : ∀ s i V y, 0 < entries (p s i) V y)
    (hw : Horizon.Wide g l w J a R S)
    (ht : Growth l (fun s => layer (T s)))
    (hm : ∀ B : ℕ, ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
      i.natAbs ≤ actual w J s → q (move i s) (R (move i s)) = p s i)
    (hu : Links l a (actual w J) U hκ hq R F T)
    (hn : ∀ n, Native g hκ hq R Y F n)
    (hz : BaseRow l (actual w J) p U) (hd : Integrability.Whole l a (actual w J) p U)
    (k : ℕ) : Shift.Ready l a (actual w J) p hp U k := by
  intro B _
  obtain ⟨r,hr,ha⟩ := simultaneous hn hw B k
  have hr' : 2 ≤ Shift.order k r := by
    unfold Shift.order
    exact (show 2 ≤ 4*(r+32) by omega).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos k)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)))
  obtain ⟨d,hd₀,C,hC,hf⟩ := Field.real b hw.active ht hw.position k B _ hr'
  obtain ⟨D',_,he⟩ := relative_bound hw.active hp hz hd B k
  refine ⟨B+1,le_rfl,r,hr,d,hd₀,max C D',hC.le.trans (le_max_left _ _),?_⟩
  intro P
  obtain ⟨p',hp'⟩ := precision hw.active k P
  have hfit := hw.bounded_fit (Shift.Scale.panel_bound hw.active (B+1)) B
  filter_upwards [ha p',hp',hfit,hm B,hu k B,hw.active.large,hf,he,nodes hw.active ht k B]
    with s ha hp' hfit hm hu hs hf he hg i hi h₁ h₂ x hx
  have hv := hm i hi h₁
  have hL := zero_le_one.trans hs
  have h₃ (z : ℝ) (hz : z ≤ max C D') := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hz hL)
  refine ⟨Field.actual hκ hq R Y u T k s i x,?_,(he i hi h₁ h₂ x hx).mono (h₃ _ (le_max_right ..)),?_⟩
  · intro j hj
    have hl := (hf i hi x hx j hj).mono le_rfl le_rfl (h₃ _ (le_max_left ..))
    rw [hv] at hl
    exact hl
  exact at_point b (hp s i) hv (hfit i hi) (hu i hi h₁ h₂ (hfit i hi) x) (ha i hi)
    (hg i hi x hx) hL hp'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end

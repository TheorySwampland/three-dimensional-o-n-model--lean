module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Duration.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Duration.Rate

/-! A single observation budget covers the bridge and the incident Gram entries. Each word keeps its own period and its own recorded visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Duration

open Filter Finset Network Meet Real
open Network.Flow (Frame Fit)
open Meet.Weight (actual threshold start)
open Reconcile.Projection (ShortRange)
open scoped Classical

variable {g : Filter ℕ} {w J : ℕ → ℝ} {H : ℕ → ℕ}
    {κ : Type} {F : Frame κ} {b l s j : ℕ}
open Depth (move)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (Growth layer)
open Rebase (price)
open Lag.Ordinary (argument)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (Y →L[ℝ] ℝ)))}
    {D η μ : ℝ}

open Reconcile.Projection (tick)

theorem past (hf : Fit F) (hp : 8 < F.period) (a c : Fin F.ends.count)
    (n : ℕ) (hn : n = 0 ∨ n = l+1) :
    tick F l (F.bridge a c n) ≤ 0 := by
  apply sub_nonpos.mpr
  exact (clock_le a c hf hp n).trans (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (by omega)))

theorem diagram (hf : Fit F) (hp : 8 < F.period) (hw : PositiveScale g w)
    (hJ : Depth.Common g w J) (hu : Depth.Uniform g w 4) (hn : ∀ n, 0 ≤ w n)
    (hr : Growth g (fun s => layer (R s))) (b k M L : ℕ)
    (hD : 1 ≤ D) (hη : 0 < η) (hμ : 0 < μ) {P : ℕ → Prop} (hP : ∀ᶠ s in g, P s) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ s in g, ∀ l < 2*depth w b s, ∀ a c : Fin F.ends.count,
      ∀ n, n = 0 ∨ n = l+1 → ∀ t : F.Tone,
      t.val.val = Flow.shrink F.ratio.val F.period F.period_pos (F.bridge a c n) →
      let i := tick F l (F.bridge a c n)
      let j := depth w d s
      let j' := offset j i
      Interval w J s j i D (F.size t) ∧ j' ≤ j ∧ L ≤ j' ∧ P (move i s) ∧
      price (argument R s i) k ≤ exp (η*j') ∧ 2*exp (-μ*j') ≤ w s^M := by
  obtain ⟨H,hH,hg⟩ := Projection.schedule hf hw b
  obtain ⟨A,ha⟩ := logarithmic hf hw b
  filter_upwards [window hw hJ hu hn hH A hD,rate hw hr k M hη hμ,eventually_ge_atTop 1]
    with d hd ht hd₁
  filter_upwards [hd,ht,ha,late hw d hd₁ L,hH.move hw hJ hP] with s hs he hf' hl hv
    l h a c n h' t h₀
  have hi := hg s l h a c n h'
  have hy := hs _ hi _ (hf' l h a c n h' t h₀)
  refine ⟨hy,?_,hl _ hy.left,hv _ hi,he _ _ hy.short hy.left⟩
  have hh := past hf hp a c n h'
  have hx := hy.time
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Duration
end

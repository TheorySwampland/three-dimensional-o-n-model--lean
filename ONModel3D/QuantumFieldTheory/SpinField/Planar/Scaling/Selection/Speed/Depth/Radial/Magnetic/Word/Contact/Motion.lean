module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Contact

/-! For the magnetic table use the same moving response as for the
finite letter words. The detector discrepancy from the restart is
removed only after both tables have been compared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Asymptotics Filter Module Reference Meet Residue
open Meet.Detection Meet.Posterior Meet.Resolvent Meet.Trajectory
open Letter (Experiment)
open Selection.Path (origin)
open Selection.Path.Move (Agree values Adjacent)
open Selection.Layer (displacement restartDisplacement Comparison)
open Selection.Layer.Word (Limits Approach)
open scoped Topology

variable {ι A X : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype A] [MeasurableSpace A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Meet.Reading.Tests A E}
    {t : Base ℕ V (E →L[ℝ] ℝ)} {l : Filter ℕ} {w J : ℕ → ℝ}
    {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
    {D : Detector A X} {L : Selection.Layer.Word.Transform V (E →L[ℝ] ℝ)}
    {H : FormalMultilinearSeries ℝ V V} {u₀ : E →L[ℝ] ℝ}
    {z : ℕ → ℤ → Letters A} {Z₀ : ∀ s i, Meet.Reading.Sample B (z s i)}
    {Λ : Meet.Reading.Exhaustion} {m k : ℕ} {K : Channel k A}
    {b : Basis ι ℝ X} {P : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}
    {H₀ : Type*} [NormedAddCommGroup H₀] {f : X → H₀}
    {sensor : X → Reader A} {src : X → Source} {Y : X → Reference.Table A}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Z : X → W} {p : ℕ → FormalMultilinearSeries ℝ X W}

theorem motion (Φ : Reference.Family K D f sensor src Y)
    {Q : Meet.Reading.Sample B (Φ.letter 0)}
    (ht : Approach l (Weight.actual w J) t Z₀ H L Q u₀)
    (hs : Compare.Response l (Weight.actual w J) t B.mass (B.cylinders.operator D) r)
    (hp : Limits l b (B.cylinders.words t r) P)
    (hK : Selection.Layer.Word.Common b K D (Φ.letter 0) P) (hl : l ≤ atTop)
    (hq : Tendsto (fun s => D.read (z s 0)) l (𝓝 (D.read (Φ.letter 0))))
    (hm : 2 ≤ m) (hw : PositiveScale l w) (hJ : ∀ᶠ s in l, 0 ≤ J s) (hj : window w =o[l] J)
    (hd : displacement D z =O[l] w)
    (hr : ∀ N : ℕ, (fun s => D.read (z (s+1) 0) - D.read (z s 1)) =O[l] fun s => w s^N)
    (hv : Comparison l (scale (restartDisplacement D z) w m) Z₀ Λ t (fun s => z (s+1)))
    (hx : ∀ x : ℕ → X, Tendsto x l (𝓝 0) → (∀ᶠ s in l, f (x s) = 0) →
      let y := fun s => D.read (Φ.letter (x s)) - D.read (z s 0)
      let a := scale y w m
      Comparison l a Z₀ Λ t (fun s _ => Φ.letter (x s)) ∧
      Agree l a (values p (fun _ => y)) (fun _ => Z ∘ x))
    (hb : BoundedCoeff l p) (hf : Fixed.Stationary l b (Experiment.drift K b D (P 0)) Z p)
    (hn : let y := restartDisplacement D z
      Agree l (scale y w m) (values p (fun _ => y)) (fun _ s => origin (p (s+1)))) :
    let u := t.drift (B.cylinders.operator D) r
    BoundedCoeff l u ∧ (∀ n, origin (u n) = displacement D z n) ∧
      Observations l b (Experiment.drift K b D (P 0)) w f Z D.read K.push p u ∧
        Adjacent l w (displacement D z) p ∧ Adjacent l w (displacement D z) u := by
  intro u
  have h₀ := ht.origin hs
  have hm' : 0 < m := by omega
  have hN : ∀ᶠ s in l, Weight.actual w J s ≤ Weight.actual w J s := .of_forall fun _ => le_rfl
  have hd' (N : ℕ) : (fun s => restartDisplacement D z s - displacement D z s) =O[l]
      fun s => w s^N := by
    refine (hr N).congr_left fun s => ?_
    rw [restartDisplacement,displacement,sub_sub_sub_cancel_right]
  have hnext := ht.restart hs hw hm' hJ hj hN hd hr hv
  obtain ⟨e,τ,hτ,hfit⟩ := hK
  obtain ⟨h₁,h₂⟩ := hfit l _ hl hp
  refine ⟨Base.drift_bound ht.bound hs.growth _,h₀,Magnetic.contact Φ e hm hw hq
    (hτ.mono_left hl) h₁ h₂ hb hf ?_ hd h₀ hnext (Path.Move.restart hb hw hm' hd hd' hn)⟩
  intro x hlim he
  obtain ⟨hc,hfull⟩ := hx x hlim he
  have hy := (Φ.small hlim he hq hw.zero (hw.pos.mono fun _ h => h.le)).displacement
  exact ⟨hfull,fun i => ht.stationary hs hw hm' hJ hj hN (p := fun s => Φ.letter (x s))
    hy (fun _ => rfl) hc i D.sites⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end

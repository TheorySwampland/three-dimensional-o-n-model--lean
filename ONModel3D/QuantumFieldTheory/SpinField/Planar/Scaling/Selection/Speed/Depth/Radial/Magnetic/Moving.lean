module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.ObservedTable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Moving

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic

open Filter Asymptotics Module Reference Meet
open Meet.Coupling Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent Meet.Green
open Chain.Scale Layer Layer.Word
open UniqueCFT.Rigidity.Arc (complexSeries scalar)
open scoped Topology Chain.Scale.Nearby

variable {A X ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype A] [MeasurableSpace A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Reading.Tests A E}
    {t : Base ℕ V (E →L[ℝ] ℝ)} {l : Filter ℕ} {n : ℕ → ℕ}
    {P : ℤ → FormalMultilinearSeries ℝ X (V × (E →L[ℝ] ℝ))}
    {D : Detector A X} {L : Transform V (E →L[ℝ] ℝ)} {H : FormalMultilinearSeries ℝ V V}
    {u₀ : E →L[ℝ] ℝ}
    {z : ℕ → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}
    {Λ : Reading.Exhaustion}

variable {w J : ℕ → ℝ} {m k : ℕ} {K : Channel k A}
    {R : Transform V E} {S U : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {Z : V →L[ℝ] X}
    {ρ κ : ℝ} {G : Potential S U (first H) Z ρ κ}

open Residue
open Letter (Experiment force)
open scoped Classical

variable [CompleteSpace V] [FiniteDimensional ℝ X] [CompleteSpace X]
    [l.NeBot] {H₀ : Type*} [NormedAddCommGroup H₀]
    {f : X → H₀} {sensor : X → Reader A} {src : X → Source}

set_option maxHeartbeats 600000 in
/-- A single moving posterior gives the raw table, the detector
series, both stationary comparisons and both adjacent steps. -/
theorem measured_contact (b : Basis ι ℝ X) (c : Letter.Pattern A → ℝ)
    (hc : ∀ x, 0 < c x) (hc' : ∀ x, c x ≤ 1)
    (hread : ∀ x, c x * ‖B.word x.1 x.2‖ ≤ 1)
    (hdec : Tendsto (fun x => c x * ‖B.word x.1 x.2‖) cofinite (𝓝 0))
    {Y : (ι → ℝ) → Nearby.TableSpace A}
    (Φ : Reference.Family K D f sensor src (Trace.table b c Y))
    {Q : Reading.Sample B (Φ.letter 0)}
    (h : Equilibrium Q D G L R u₀)
    (hp : Kernel.Normalized H L Q.law B.mass (B.cylinders.operator D) P)
    (hfix : Common b K D (Φ.letter 0) (profile b B (Φ.letter 0) P))
    (hl : l ≤ atTop) (ht : Approach l n t Z₀ H L Q u₀)
    (hz : ∀ i S x, Tendsto (fun s => entries (z s i) S x) l (𝓝 (entries (Φ.letter 0) S x)))
    (hm : 2 ≤ m) (hw : PositiveScale l w) (hJ : ∀ᶠ s in l, 0 ≤ J s) (hj : window w =o[l] J)
    (hn : ∀ᶠ s in l, Weight.actual w J s ≤ n s)
    (hd : displacement D z =O[l] w)
    (hr : ∀ N : ℕ, (fun s => D.read (z (s+1) 0) - D.read (z s 1)) =O[l] fun s => w s^N)
    (hv : Comparison l (scale (restartDisplacement D z) w m) Z₀ Λ t (fun s => z (s+1)))
    (hv' : ObservedTable.Control l (scale (restartDisplacement D z) w m) Z₀ Λ
      (fun s => z (s+1)) c)
    (hY : AnalyticAt ℝ Y 0)
    (hI : ∀ x, complexSeries ι (MvPowerSeries.C (c x) * profile b B (Φ.letter 0) P 0 x) -
      scalar (fun y => Y y x) ∈ forceIdeal
        (Experiment.drift K b D (profile b B (Φ.letter 0) P 0)))
    (hx : ∀ x : ℕ → X, Tendsto x l (𝓝 0) → (∀ᶠ s in l, f (x s) = 0) →
      let y := fun s => D.read (Φ.letter (x s)) - D.read (z s 0)
      let a := scale y w m
      Comparison l a Z₀ Λ t (fun s _ => Φ.letter (x s)) ∧
        ObservedTable.Control l a Z₀ Λ (fun s _ => Φ.letter (x s)) c) :
    ∃ r : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ))),
      let raw := Report.raw (Alphabet.read B c hc hread) t r
      let u := t.drift (B.cylinders.operator D) r
      BoundedCoeff l u ∧ (∀ s, Path.origin (u s) = displacement D z s) ∧
      (∀ s, Path.origin (raw s) = Nearby.table c hc hc' (z s 0)) ∧
      Observations l b (Experiment.drift K b D (profile b B (Φ.letter 0) P 0)) w f
        (Y ∘ b.equivFunL) D.read K.push raw u ∧
      Path.Move.Adjacent l w (displacement D z) raw ∧
      Path.Move.Adjacent l w (displacement D z) u := by
  have hm' : 0 < m := by omega
  obtain ⟨r,hs,hh,hb,ho⟩ := h.moving b hp ht hz hw hJ hj hn
  obtain ⟨e,τ,hτ,hfit⟩ := hfix
  obtain ⟨h₀,h₁⟩ := hfit l _ hl hh
  have hlim := detector_limit D (hz 0)
  have hstep := ht.restart hs hw hm' hJ hj hn hd hr hv
  have hnxt := ObservedTable.restart ht hs hw hm' hJ hj hn hd hr hv c hc hread hc' hv'
  have hf := stationary hh hc hread hdec (signal_bound ht.bound hs.growth 0) hY
    (F := force K b D (profile b B (Φ.letter 0) P 0)) hI
  refine ⟨r,hb,ho,ObservedTable.origin ht hs c hc hread hc',
    contact Φ e hm hw hlim (hτ.mono_left hl) h₀ h₁
      (ObservedTable.bounded ht hs c hc hread) hf ?_ hd ho hstep hnxt⟩
  intro x hu hu'
  obtain ⟨hv,hc₀⟩ := hx x hu hu'
  have hy := (Φ.small hu hu' hlim hw.zero (hw.pos.mono fun _ h => h.le)).displacement
  obtain ⟨ha,hb,hy'⟩ := Layer.Word.room hw hm' hJ hj hn hy
  refine ⟨?_,fun i => ht.stationary hs hw hm' hJ hj hn
      (p := fun s => Φ.letter (x s)) hy (fun _ => rfl) hv i D.sites⟩
  have htable := ObservedTable.compare ht hs ha hb hy' (Eventually.of_forall fun _ => rfl)
    hv c hc hread hc' hc₀
  exact htable.trans (Path.Move.Agree.eq fun _ =>
    (Trace.eventually_table b hc hc' Φ hu hu').mono fun _ h => h.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic
end

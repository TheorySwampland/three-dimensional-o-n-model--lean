module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Moving

/-! The stationary chart and the estimates on actual word jets give
the measured contact and both adjacent steps on the same series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual

open Filter Module Reference Meet Meet.Reading Meet.Posterior Meet.Resolvent
open Chain.Scale.Report (Track gap)
open Chain.Scale Layer Residue Asymptotics
open UniqueCFT.Rigidity.Arc (complexSeries scalar)
open scoped Topology Chain.Scale.Nearby Classical

variable {A X ι : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [CompleteSpace X]
    {H : Type*} [NormedAddCommGroup H] {f : X → H}
    {k m : ℕ} {K : Channel k A} {D : Detector A X}
    {sensor : X → Reader A} {src : X → Source}
    {κ : ℝ} {l g : Filter ℕ} {w J : ℕ → ℝ} {z : ℕ → ℤ → Letters A}
    {F : ℕ → Row (Test.tests A) X} {r : Row (Test.tests A) X}
    {c : Letter.Pattern A → ℝ} {Y : (ι → ℝ) → Chain.Scale.Nearby.TableSpace A}

variable [l.NeBot] {p : Letter.Pattern A → MvPowerSeries ι ℝ}

theorem measured (b : Basis ι ℝ X) (Φ : Family K D f sensor src (Trace.table b c Y))
    (hc : ∀ x, 0 < c x) (hcost : Priced c) (hY : AnalyticAt ℝ Y 0)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hκ : ∀ q, K.push q = q → Lower q κ)
    (hd : r.forward D = FormalMultilinearSeries.id ℝ X 0)
    (hs : ∀ x, first (r.forward (D.pull K)) x = x) (hF : Row.Returns g F r)
    (h : Linked l w m K (Φ.letter 0) κ D (fun s => z (s+1)) z)
    (hn : Row.Estimates l (size D (fun s => z (s+1)) z w m) F
      (gap D (fun s => z (s+1)) z) h.change)
    (hx : ∀ x : ℕ → X, Tendsto x l (𝓝 0) →
      (∀ s, ‖x s‖ ≤ Φ.radius ∧ f (x s) = 0) →
      let p := fun s (_ : ℤ) => Φ.letter (x s)
      Track l w K (Φ.letter 0) p κ →
      ∃ h' : Linked l w m K (Φ.letter 0) κ D p z,
        Row.Estimates l (size D p z w m) F (gap D p z) h'.change)
    (hsmall : ∀ x, c x ≤ 1) (hread : ∀ x, c x * ‖(Test.tests A).word x.1 x.2‖ ≤ 1)
    (hdec : Tendsto (fun x => c x * ‖(Test.tests A).word x.1 x.2‖) cofinite (𝓝 0))
    (hf : K.push (Φ.letter 0) = Φ.letter 0)
    (hp : Chart.words b (Φ.letter 0) r = p) (he : Letter.Carries K p (Letter.force K b D p))
    (hI : ∀ x, complexSeries ι (MvPowerSeries.C (c x) * p x) - scalar (fun y => Y y x) ∈
      forceIdeal (Letter.Experiment.drift K b D p))
    (ht : l ≤ atTop) (hm : 2 ≤ m) (hw' : displacement D z =O[l] w)
    (hr : ∀ N : ℕ, (fun s => D.read (z (s+1) 0) - D.read (z s 1)) =O[l] fun s => w s^N) :
    let Z₀ := Test.samples h.lower h.source.floor
    let t := Row.base Z₀ (Row.rows w J F) (D.pull K)
    ∃ R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (Test.Space A →L[ℝ] ℝ))),
      let raw := Report.raw (Alphabet.read (Test.tests A) c hc hread) t R
      let u := t.drift ((Test.tests A).cylinders.operator D) R
      BoundedCoeff l u ∧ (∀ s, Path.origin (u s) = displacement D z s) ∧
      (∀ s, Path.origin (raw s) = Nearby.table c hc hsmall (z s 0)) ∧
      Observations l b (Letter.Experiment.drift K b D p) w f
        (Y ∘ b.equivFunL) D.read K.push raw u ∧
      Path.Move.Adjacent l w (displacement D z) raw ∧
      Path.Move.Adjacent l w (displacement D z) u := by
  have hd₀ (x : X) : (Test.tests A).cylinders.operator D (first r.terms x) = x := by
    change first (r.forward D) x = x
    rw [hd,first_apply,FormalMultilinearSeries.id_apply_one]
  obtain ⟨hu,ha,hz,hv,hv',hx⟩ := inputs b Φ hc hcost hY hw hJ hl hκ hd₀ hs hF h hn hx
  obtain ⟨P,hnorm,hp₀,_,_,hfix⟩ := Chart.common b _ D hf hd hs (by rw [hp]; exact he) hu cubes
  have hlim : PositiveScale l w := ⟨hw.pos.filter_mono hl,hw.zero.mono_left hl⟩
  have hP := hp₀.trans hp
  obtain ⟨R,hR⟩ := measured_contact b c hc hsmall hread hdec Φ hu hnorm hfix ht ha hz hm hlim
    (hJ.nonneg.filter_mono hl) (hJ.room.mono hl) (.of_forall fun _ => le_rfl) hw' hr hv hv' hY
    (by rw [hP]; exact hI) hx
  rw [hP] at hR
  exact ⟨R,hR⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Ray

/-! One row solution for all word limits, the two comparisons,
and both forms of the measured contact. The response equation is
retained on moving layers throughout the visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label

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

variable {S : ℕ → ℕ} {G : ∀ j, ℕ → X → Reverse.Row A (S j)}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
theorem rows (b : Basis ι ℝ X) (Φ : Family K D f sensor src (Trace.table b c Y))
    (hc : ∀ x, 0 < c x) (hcost : Priced c) (hY : AnalyticAt ℝ Y 0)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hκ : ∀ q, K.push q = q → Lower q κ)
    (e : Letter.Experiment K b D p (Φ.letter 0)) (ha : Ray.Aligned g z b D p G)
    (h : Linked l w m K (Φ.letter 0) κ D (fun s => z (s+1)) z)
    (hn : Ray.Fits h G)
    (hx : ∀ x : ℕ → X, Tendsto x l (𝓝 0) →
      (∀ s, ‖x s‖ ≤ Φ.radius ∧ f (x s) = 0) →
      let y := fun s (_ : ℤ) => Φ.letter (x s)
      Track l w K (Φ.letter 0) y κ →
      ∃ h' : Linked l w m K (Φ.letter 0) κ D y z, Ray.Fits h' G)
    (hsmall : ∀ x, c x ≤ 1) (hread : ∀ x, c x * ‖(Test.tests A).word x.1 x.2‖ ≤ 1)
    (hdec : Tendsto (fun x => c x * ‖(Test.tests A).word x.1 x.2‖) cofinite (𝓝 0))
    (hI : ∀ x, complexSeries ι (MvPowerSeries.C (c x) * p x) - scalar (fun y => Y y x) ∈
      forceIdeal (Letter.Experiment.drift K b D p))
    (ht : l ≤ atTop) (hm : 2 ≤ m) (hw' : displacement D z =O[l] w)
    (hr : ∀ N : ℕ, (fun s => D.read (z (s+1) 0) - D.read (z s 1)) =O[l] fun s => w s^N) :
    ∃ r, Row.Returns g (measured_rows G) r ∧
    let Q := Test.sample _ (Reading.positive h.floor h.lower)
    let Z₀ := Test.samples h.lower h.source.floor
    let t := Row.base Z₀ (Row.rows w J (measured_rows G)) (D.pull K)
    let B := Test.tests A
    Layer.Word.Approach l (Weight.actual w J) t Z₀ (r.forward (D.pull K))
      (r.posterior Q.law) Q Q.law ∧
    Tendsto (fun s => D.read (z s 0)) l (𝓝 (D.read (Φ.letter 0))) ∧
    Comparison l (scale (restartDisplacement D z) w m) Z₀ cubes t (fun s => z (s+1)) ∧
    (∀ x : ℕ → X, Tendsto x l (𝓝 0) → (∀ᶠ s in l, f (x s) = 0) →
      let y := fun s => D.read (Φ.letter (x s)) - D.read (z s 0)
      Comparison l (scale y w m) Z₀ cubes t (fun s _ => Φ.letter (x s))) ∧
    ∃ (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (Test.Space A →L[ℝ] ℝ))))
      (P : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ),
      Compare.Response l (Weight.actual w J) t B.mass (B.cylinders.operator D) R ∧
      Layer.Word.Limits l b (B.cylinders.words t R) P ∧
      Layer.Word.Common b K D (Φ.letter 0) P ∧
      P 0 = p ∧ P 1 = Letter.update K _ p ∧
      Exact l (Weight.actual w J) t R ∧
      Measured b K D p f Y hc hsmall hread l w z t R ∧
      ∀ j x, P (j+1) x = MvPowerSeries.subst (Letter.step (Letter.force K b D p)) (P j x) := by
  have : g.NeBot := neBot_of_le hl
  obtain ⟨r,hF,hd,hs,hp⟩ := ha.stationary e (directions X)

  have hv₀ (x : X) : (Test.tests A).cylinders.operator D (first r.terms x) = x := by
    change first (r.forward D) x = x
    rw [hd,first_apply,FormalMultilinearSeries.id_apply_one]
  obtain ⟨hu,happ,hz,hv,hv',hx'⟩ := inputs b Φ hc hcost hY hw hJ hl hκ hv₀ hs hF h
    (ha.expansion h hw hJ hl hn) (by
      intro x hx₁ hx₂ y hy
      obtain ⟨h',hfit⟩ := hx x hx₁ hx₂ hy
      exact ⟨h',ha.expansion h' hw hJ hl hfit⟩)
  obtain ⟨P,hnorm,hp₀,hp₁,hstep,hfix⟩ := Chart.common b _ D e.fixed hd hs
    (by rw [hp]; exact e.carries) hu cubes
  have hlim : PositiveScale l w := ⟨hw.pos.filter_mono hl,hw.zero.mono_left hl⟩
  obtain ⟨R,hr',hP,he⟩ := moving hu b hnorm happ hz hlim (hJ.nonneg.filter_mono hl)
    (hJ.room.mono hl) (.of_forall fun _ => le_rfl)
  rw [hp] at hp₁ hstep
  have h₀ := Layer.Word.detector_limit D (hz 0)
  refine ⟨r,hF,happ,h₀,hv,fun x hx hf => (hx' x hx hf).1,
    R,_,hr',hP,hfix,hp₀.trans hp,hp₁,he,?_,hstep⟩
  exact read b Φ hc hcost hY hlim hJ hl hκ h
    (fun x ht' ha' hp' => Exists.choose (hx x ht' ha' hp')) happ h₀ hv
    (fun x hx hf => (hx' x hx hf).1) hr' hP hfix (hp₀.trans hp)
    hsmall hread hdec hI ht hm hw' hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label
end

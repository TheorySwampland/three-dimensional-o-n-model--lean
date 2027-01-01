module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Ray

/-! The measured sequence, the comparison with the next layer,
and all stationary sequences use the same polynomial expansion. -/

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

variable {S : ℕ → ℕ} {G : ∀ j, ℕ → X → Reverse.Row A (S j)}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
theorem visit_rows (b : Basis ι ℝ X) (Φ : Family K D f sensor src (Trace.table b c Y))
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
      ∃ h' : Linked l w m K (Φ.letter 0) κ D y z, Ray.Fits h' G) :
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
      ∀ j x, P (j+1) x = MvPowerSeries.subst (Letter.step (Letter.force K b D p)) (P j x) := by
  have : g.NeBot := neBot_of_le hl
  obtain ⟨r,hF,hd,hs,hp⟩ := ha.stationary e (directions X)
  refine ⟨r,hF,visit b Φ hc hcost hY hw hJ hl hκ hd hs hF h
    (ha.expansion h hw hJ hl hn) ?_ e.fixed hp e.carries⟩
  intro x ht hv y hy
  obtain ⟨h',hfit⟩ := hx x ht hv hy
  exact ⟨h',ha.expansion h' hw hJ hl hfit⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label.Observe

/-! Convert actual estimates to interlaced table and detector
readings without choosing the response a second time. -/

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
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {H : Type*} [NormedAddCommGroup H] {f : X → H}
    {k m : ℕ} {K : Channel k A} {D : Detector A X}
    {sensor : X → Reader A} {src : X → Source}
    {κ : ℝ} {l g : Filter ℕ} {w J : ℕ → ℝ} {z : ℕ → ℤ → Letters A}
    {F : ℕ → Row (Test.tests A) X} {r : Row (Test.tests A) X}
    {c : Letter.Pattern A → ℝ} {Y : (ι → ℝ) → Chain.Scale.Nearby.TableSpace A}

variable [l.NeBot] {p : Letter.Pattern A → MvPowerSeries ι ℝ}


variable {Z₀ : ∀ s i, Sample (Test.tests A) (z s i)}
    {t : Base ℕ X (Test.Space A →L[ℝ] ℝ)}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (Test.Space A →L[ℝ] ℝ)))}
    {P : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}

def Measured (b : Basis ι ℝ X) (K : Channel k A) (D : Detector A X)
    (p : Letter.Pattern A → MvPowerSeries ι ℝ)
    (f : X → H) (Y : (ι → ℝ) → Nearby.TableSpace A)
    (hc : ∀ x, 0 < c x) (hsmall : ∀ x, c x ≤ 1)
    (hread : ∀ x, c x * ‖(Test.tests A).word x.1 x.2‖ ≤ 1)
    (l : Filter ℕ) (w : ℕ → ℝ) (z : ℕ → ℤ → Letters A)
    (t : Base ℕ X (Test.Space A →L[ℝ] ℝ))
    (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (Test.Space A →L[ℝ] ℝ)))) : Prop :=
  let raw := Report.raw (Alphabet.read (Test.tests A) c hc hread) t R
  let u := t.drift ((Test.tests A).cylinders.operator D) R
  BoundedCoeff l u ∧ (∀ s, Path.origin (u s) = displacement D z s) ∧
  (∀ s, Path.origin (raw s) = Nearby.table c hc hsmall (z s 0)) ∧
  Observations l b (Letter.Experiment.drift K b D p) w f
    (Y ∘ b.equivFunL) D.read K.push raw u ∧
  Path.Move.Adjacent l w (displacement D z) raw ∧
  Path.Move.Adjacent l w (displacement D z) u

set_option maxHeartbeats 1100000 in
theorem read (b : Basis ι ℝ X) (Φ : Family K D f sensor src (Trace.table b c Y))
    (hc : ∀ x, 0 < c x) (hcost : Priced c) (hY : AnalyticAt ℝ Y 0)
    (hw : PositiveScale l w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hκ : ∀ q, K.push q = q → Lower q κ)
    (h : Linked l w m K (Φ.letter 0) κ D (fun s => z (s+1)) z)
    (hx : ∀ x : ℕ → X, Tendsto x l (𝓝 0) →
      (∀ s, ‖x s‖ ≤ Φ.radius ∧ f (x s) = 0) →
      let y := fun s (_ : ℤ) => Φ.letter (x s)
      Track l w K (Φ.letter 0) y κ → Linked l w m K (Φ.letter 0) κ D y z)
    {Q : Sample (Test.tests A) (Φ.letter 0)}
    (ha : Layer.Word.Approach l (Weight.actual w J) t Z₀
      (r.forward (D.pull K)) (r.posterior Q.law) Q Q.law)
    (hz : Tendsto (fun s => D.read (z s 0)) l (𝓝 (D.read (Φ.letter 0))))
    (hv : Comparison l (scale (restartDisplacement D z) w m) Z₀ cubes t (fun s => z (s+1)))
    (hu : ∀ x : ℕ → X, Tendsto x l (𝓝 0) → (∀ᶠ s in l, f (x s) = 0) →
      let y := fun s => D.read (Φ.letter (x s)) - D.read (z s 0)
      Comparison l (scale y w m) Z₀ cubes t (fun s _ => Φ.letter (x s)))
    (hs : Compare.Response l (Weight.actual w J) t (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hh : Layer.Word.Limits l b ((Test.tests A).cylinders.words t R) P)
    (hf : Layer.Word.Common b K D (Φ.letter 0) P) (he : P 0 = p)
    (hsmall : ∀ x, c x ≤ 1) (hread : ∀ x, c x * ‖(Test.tests A).word x.1 x.2‖ ≤ 1)
    (hdec : Tendsto (fun x => c x * ‖(Test.tests A).word x.1 x.2‖) cofinite (𝓝 0))
    (hI : ∀ x, complexSeries ι (MvPowerSeries.C (c x) * p x) - scalar (fun y => Y y x) ∈
      forceIdeal (Letter.Experiment.drift K b D p))
    (ht : l ≤ atTop) (hm : 2 ≤ m) (hw' : displacement D z =O[l] w)
    (hr : ∀ N : ℕ, (fun s => D.read (z (s+1) 0) - D.read (z s 1)) =O[l] fun s => w s^N) :
    Measured b K D p f Y hc hsmall hread l w z t R := by
  rw [← he] at hI ⊢
  refine observe b c hc hsmall hread hdec Φ hs hh hf ht ha hz hm hw
    (hJ.nonneg.filter_mono hl) (hJ.room.mono hl) (.of_forall fun _ => le_rfl)
    hw' hr hv (h.control Z₀ hc hcost) hY hI (Actual.stationary Φ hκ ?_ ?_)
  · exact fun S x => (Trace.analytic b (c := c) hY ⟨S,x⟩).continuousAt
  intro x h₁ h₂ y hy
  exact ⟨hu x h₁ (.of_forall fun s => (h₂ s).2),(hx x h₁ h₂ hy).control Z₀ hc hcost⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label
end

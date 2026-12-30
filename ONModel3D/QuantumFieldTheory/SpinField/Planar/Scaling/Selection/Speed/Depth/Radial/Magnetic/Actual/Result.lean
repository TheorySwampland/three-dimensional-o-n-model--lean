module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace

/-! The same measured word coefficients give the moving equation,
the adjacent comparison and every stationary comparison. The table
price is chosen before any second trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual

open Filter Module Reference Meet Meet.Reading Meet.Posterior
open Chain.Scale.Report (Track gap)
open scoped Topology Chain.Scale.Nearby

variable {A X ι : Type} [Fintype ι] [Fintype A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {H : Type*} [NormedAddCommGroup H] {f : X → H}
    {k m : ℕ} {K : Channel k A} {D : Detector A X}
    {sensor : X → Reader A} {src : X → Source}
    {κ : ℝ} {l g : Filter ℕ} {w J : ℕ → ℝ} {z : ℕ → ℤ → Letters A}
    {F : ℕ → Row (Test.tests A) X} {r : Row (Test.tests A) X}
    {c : Letter.Pattern A → ℝ} {Y : (ι → ℝ) → Chain.Scale.Nearby.TableSpace A}

/-- All layer comparisons are obtained on the same graph depth, with
the same detector and a single stationary word series. -/
theorem inputs (b : Basis ι ℝ X) (Φ : Family K D f sensor src (Trace.table b c Y))
    (hc : ∀ x, 0 < c x) (hcost : Priced c) (hY : AnalyticAt ℝ Y 0)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hκ : ∀ q, K.push q = q → Lower q κ)
    (hd : ∀ x, (Test.tests A).cylinders.operator D (first r.terms x) = x)
    (hs : ∀ x, first (r.forward (D.pull K)) x = x) (hF : Row.Returns g F r)
    (h : Linked l w m K (Φ.letter 0) κ D (fun s => z (s+1)) z)
    (hn : Row.Estimates l (size D (fun s => z (s+1)) z w m) F
      (gap D (fun s => z (s+1)) z) h.change)
    (hx : ∀ x : ℕ → X, Tendsto x l (𝓝 0) →
      (∀ s, ‖x s‖ ≤ Φ.radius ∧ f (x s) = 0) →
      let p := fun s (_ : ℤ) => Φ.letter (x s)
      Track l w K (Φ.letter 0) p κ →
      ∃ h' : Linked l w m K (Φ.letter 0) κ D p z,
        Row.Estimates l (size D p z w m) F (gap D p z) h'.change) :
    let Q := Test.sample _ (Reading.positive h.floor h.lower)
    let Z₀ := Test.samples h.lower h.source.floor
    let t := Row.base Z₀ (Row.rows w J F) (D.pull K)
    Layer.Word.Equilibrium Q D (Row.neutral hs)
      (r.posterior Q.law) (r.backward Q.law) Q.law ∧
    Layer.Word.Approach l (Weight.actual w J) t Z₀
      (r.forward (D.pull K)) (r.posterior Q.law) Q Q.law ∧
    (∀ i S x, Tendsto (fun s => entries (z s i) S x) l (𝓝 (entries (Φ.letter 0) S x))) ∧
    Layer.Comparison l (scale (Layer.restartDisplacement D z) w m) Z₀ cubes t (fun s => z (s+1)) ∧
    ObservedTable.Control l (scale (Layer.restartDisplacement D z) w m) Z₀ cubes
      (fun s => z (s+1)) c ∧
    ∀ x : ℕ → X, Tendsto x l (𝓝 0) → (∀ᶠ s in l, f (x s) = 0) →
      let y := fun s => D.read (Φ.letter (x s)) - D.read (z s 0)
      let a := scale y w m
      Layer.Comparison l a Z₀ cubes t (fun s _ => Φ.letter (x s)) ∧
        ObservedTable.Control l a Z₀ cubes (fun s _ => Φ.letter (x s)) c := by
  intro Q Z₀ t
  obtain ⟨hv,hv'⟩ := h.endpoint hw hJ hl hc hcost hn
  refine ⟨Row.equilibrium Q r D (D.pull K) hd hs,
    (hF.follows hw hJ hl).approach Q Z₀ _ (Test.mild l h.lower h.source.floor),
    fixed_entries h.source h.speed,hv,hv',stationary Φ hκ ?_ ?_⟩
  · exact fun S x => (Trace.analytic b (c := c) hY ⟨S,x⟩).continuousAt
  intro x h₁ h₂ p hp
  obtain ⟨h',he⟩ := hx x h₁ h₂ hp
  exact h'.endpoint hw hJ hl hc hcost he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual
end

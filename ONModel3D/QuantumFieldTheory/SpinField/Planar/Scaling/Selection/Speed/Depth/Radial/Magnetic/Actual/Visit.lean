module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Contact

/-! Supply the actual posterior response used by the magnetic
renewal, together with the same stationary profile and comparisons. -/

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

theorem visit (b : Basis ι ℝ X) (Φ : Family K D f sensor src (Trace.table b c Y))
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
    (hf : K.push (Φ.letter 0) = Φ.letter 0)
    (hp : Chart.words b (Φ.letter 0) r = p) (he : Letter.Carries K p (Letter.force K b D p)) :
    let Q := Test.sample _ (Reading.positive h.floor h.lower)
    let Z₀ := Test.samples h.lower h.source.floor
    let t := Row.base Z₀ (Row.rows w J F) (D.pull K)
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
  intro Q Z₀ t B
  have hd₀ (x : X) : (Test.tests A).cylinders.operator D (first r.terms x) = x := by
    change first (r.forward D) x = x
    rw [hd,first_apply,FormalMultilinearSeries.id_apply_one]
  obtain ⟨hu,ha,hz,hv,_,hx⟩ := inputs b Φ hc hcost hY hw hJ hl hκ hd₀ hs hF h hn hx
  obtain ⟨P,hnorm,hp₀,hp₁,hstep,hfix⟩ := Chart.common b _ D hf hd hs (by rw [hp]; exact he) hu cubes
  have hlim : PositiveScale l w := ⟨hw.pos.filter_mono hl,hw.zero.mono_left hl⟩
  obtain ⟨R,hr,hp',_⟩ := hu.moving b hnorm ha hz hlim (hJ.nonneg.filter_mono hl)
    (hJ.room.mono hl) (.of_forall fun _ => le_rfl)
  rw [hp] at hp₁ hstep
  exact ⟨ha,Layer.Word.detector_limit D (hz 0),hv,fun x ht hf => (hx x ht hf).1,
    R,_,hr,hp',hfix,hp₀.trans hp,hp₁,hstep⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual
end

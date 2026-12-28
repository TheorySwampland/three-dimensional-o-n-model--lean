module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Layer.Data

/-! Convert measurements in the letter variable to the magnetic
arrays used in the resolution argument. The same measured step gives
the secant and the endpoint estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter Module Meet Selection.Path Selection.Path.Series
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X E V U H B Λ : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
    {h : X → H} {l : Filter ℕ} {x : ℕ → E} {w ε : ℕ → ℝ} {f : X → X}

theorem Layer.actual (a : Layer S b F h l x w ε B Λ)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hZ : AnalyticAt ℝ S.Z 0) (hD : S.D (S.Z 0) = 0)
    (hdim : Module.finrank ℝ X = Module.finrank ℝ E)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ i, 0 < w i)
    (hl : Restriction.Limits l S.Z f a.raw a.u) (k : ℕ) :
    Nonempty (Actual (S.replace f) h l x w ε k B Λ) := by
  have hpos := Eventually.of_forall (f := l) hn
  have hcolumn : BoundedCoeff l (S.column a.Q) :=
    centered_bounded (bounded_linear S.detector a.corrected)
  obtain ⟨A, _, hA, hsec, _, _, _, _⟩ :=
    a.translate.secant hcolumn a.letter a.upper hw hpos
  have hfirst := a.observed.finite.first hz hd hZ
  have hflat := a.observed.drift.flat hz hd
  obtain ⟨φ, Y, g, c, hφ, hY, hg, hy, ht, he, he'⟩ :=
    (S.replace f).recenter hZ a.table a.drift hD hdim hw hpos a.observed.bounded a.letter
      a.corrected a.bounded a.correction (hfirst 0).1 a.column hA hsec a.table_eq a.drift_eq
      hflat (fun v => (hfirst v).2) hl
  have ha := a.translate.advance hcolumn (fun _ => centered_zero _) hφ a.measured hw
    (fun i => (hn i).le) a.upper k
  refine ⟨a.raw, a.u, φ, Y, g, c, ?_, ?_, hy, hflat, (fun v => (hfirst v).2), ht,
    a.read, a.channel, a.observed.positive, a.velocity, (fun i => origin (a.u i)),
    a.response, a.injective, a.upper, a.lower, a.first, ha, a.op, a.bound, ?_, a.p, a.d,
    a.table, a.drift, he, he'⟩
  · filter_upwards [a.base, hY] with n hn' hY'
    rw [hY']
    exact hn'
  · filter_upwards [a.measured] with n hs
    rw [hg, hs]
  exact a.compatible.mono fun _ hs => ⟨hs.mem, hs.table, hs.last⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Visit.Data

/-! Construct the magnetic-coordinate inputs in a single change of
variables. The starting data use only the letter variables, the raw and
corrected tables, and the two differentiated constraints before the
Jacobian is cancelled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.ReferenceData

open Filter Meet Selection.Path Selection.Path.Series
open scoped Topology

variable {ι X E U V : Type*} {T : ℝ → Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
  (S : ReferenceData X E V U T) {l : Filter ι} {w : ι → ℝ}
  {raw Q : Family ι X V} {u : Family ι X X} {b : Family ι X E}
  {A : Family ι X (X →L[ℝ] E)}
  {p : FormalMultilinearSeries ℝ V (E →L[ℝ] U)}
  {d : FormalMultilinearSeries ℝ V (E →L[ℝ] E)}

def column (Q : Family ι X V) : Family ι X E :=
  fun s => centered (S.detector.compFormalMultilinearSeries (Q s))

theorem recenter (hZ : AnalyticAt ℝ S.Z 0)
    (hW : HasFPowerSeriesAt S.W p (S.Z 0)) (hD : HasFPowerSeriesAt S.D d (S.Z 0))
    (hd : S.D (S.Z 0) = 0) (hdim : Module.finrank ℝ X = Module.finrank ℝ E)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ s in l, 0 < w s)
    (hraw : BoundedCoeff l raw) (hu : BoundedCoeff l u) (hQ : BoundedCoeff l Q)
    (hb : BoundedCoeff l b) (hc : Multiple l w (Q-raw) u)
    (h₀ : Tendsto (fun s => origin (raw s)) l (𝓝 (S.Z 0)))
    (hπ : LowerBound l (S.column Q))
    (hA : Factor l w b u A) (hs : Modulo l w u A (fun s => (S.column Q s).derivSeries))
    (ht : Modulo l w u (fun s => (S.L.compFormalMultilinearSeries (Q s)).derivSeries)
      ((fun s => substitute p (S.Z 0) (Q s)) ⋄ (fun s => (S.column Q s).derivSeries)))
    (hg : Modulo l w u (fun s => (b s).derivSeries)
      ((fun s => substitute d (S.Z 0) (Q s)) ⋄ (fun s => (S.column Q s).derivSeries)))
    (hflat : ∀ v : X, ∀ j ≤ 1, Tendsto (fun s => u s j (fun _ => v)) l (𝓝 0))
    (hline : ∀ v : X, ∃ a, Expands (fun t => S.Z (t • v)) a ∧
      Tendsto (fun s => raw s 1 (fun _ => v)) l (𝓝 (a 1)))
    (hl : Restriction.Limits l S.Z S.f raw u) :
    ∃ (φ : Family ι X E) (Y : Family ι E V) (g : Family ι E E),
      Coordinates l w S.detector raw u φ Y g ∧
      φ =ᶠ[l] S.column Q ∧ (fun s => origin (Y s)) =ᶠ[l] (fun s => origin (Q s)) ∧
      (∀ s, origin (g s) = origin (b s)) ∧ Tendsto (fun s => origin (Y s)) l (𝓝 (S.Z 0)) ∧
      ArcTest l S.P S.jacobian (S.L ∘ S.Z) S.f (S.W ∘ S.Z) (S.D ∘ S.Z) ∧
      Multiple l w (fun s => (S.L.compFormalMultilinearSeries (Y s)).derivSeries -
        substitute p (S.Z 0) (Y s)) g ∧
      Multiple l w (fun s => (g s).derivSeries - substitute d (S.Z 0) (Y s)) g := by
  obtain ⟨φ, ψ, Y, g, r, c, hφ, hY, hstep, hr, hcomp, hF⟩ :=
    exists_coordinates hu hQ hb hc hA hπ hdim
  have hpos := hn.mono fun _ hi => hi.le
  have hu₀ : Tendsto (fun s => origin (u s)) l (𝓝 0) := hflat 0 0 (Nat.zero_le _)
  have hY₀ : (fun s => origin (Y s)) =ᶠ[l] fun s => origin (Q s) := by
    filter_upwards [hr] with s hi
    rw [← hi, origin_comp]
  have hy : Tendsto (fun s => origin (Y s)) l (𝓝 (S.Z 0)) := by
    have he := ((Modulo.iff_multiple hpos).mpr hc).origin_limit hpos hw hu₀
    have he' := he.add h₀
    rw [zero_add] at he'
    exact he'.congr' (by simpa only [sub_add_cancel] using hY₀.symm)
  have hJ : Close l w (fun s => (S.column Q s).derivSeries)
      (fun s => (φ s).derivSeries) := by
    apply Close.of_eventually
    filter_upwards [hφ] with s hi n x
    rw [hi]
    rfl
  have hsec := hs.trans (hJ.modulo u)
  have hlim := secant_limit c hsec hw hpos hZ hflat hline
  have hf : Multiple l w (fun s => (S.L.compFormalMultilinearSeries (Y s)).derivSeries -
      substitute p (S.Z 0) (Y s)) g := by
    have he := ht.trans ((hJ.modulo u).after (Restriction.bounded_substitute hW hQ
      (hy.congr' hY₀)))
    refine r.equation he ?_ ?_ c.inverse (bounded_linear S.L c.table)
      (Restriction.bounded_substitute hW c.table hy) c.drift hF hsec hdim hw hn hu₀
    · filter_upwards [hr] with s hi
      rw [linear_comp, hi]
    filter_upwards [hr] with s hi
    rw [substitute_comp, hi]
  have hf' : Multiple l w (fun s => (g s).derivSeries - substitute d (S.Z 0) (Y s)) g := by
    have he := hg.trans ((hJ.modulo u).after (Restriction.bounded_substitute hD hQ
      (hy.congr' hY₀)))
    refine r.equation he hcomp ?_ c.inverse c.drift
      (Restriction.bounded_substitute hD c.table hy) c.drift hF hsec hdim hw hn hu₀
    filter_upwards [hr] with s hi
    rw [substitute_comp, hi]
  refine ⟨φ, Y, g, c, hφ, hY₀, ?_, hy,
    hl.test hZ hw hpos c hraw hF hlim hy hW hD hd hf hf', hf, hf'⟩
  intro s
  rw [hstep, origin_comp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.ReferenceData
end

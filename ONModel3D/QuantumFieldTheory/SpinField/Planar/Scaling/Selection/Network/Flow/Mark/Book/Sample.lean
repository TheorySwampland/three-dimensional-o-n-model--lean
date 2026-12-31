module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.External
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Read

/-! The exact stationary replacement for the signed average of any atomic input and any remote observation. The left side inserts no new marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Letter.Period Letter.Period.Magnetic Germ Slot
open scoped Classical

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [DecidableEq ι] {F : Frame κ} {u γ Δ : ℝ} {η : Wide}
    {o : F.Tables} {k : ℕ} {D : ι → MvPowerSeries ι ℝ} {M : ℕ}
    {x : (ι → ℝ) → Table.Map F.Tone} {O : Family}
local notation "J" => Separated.Quotient D M

set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 2500 in
set_option maxHeartbeats 1800000 in
theorem sample_orbit (h : Room F u η γ) (p : Placement F u)
    (s : SpectralWindow o η Δ γ) (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)
    {L : Form J} {A : Module.End J (κ → J)} {b : Book κ}
    (he : F.ends = b.ends) (hd : ∀ y, gram F L (A y) = y)
    (hs : Similar L) (hi : Orbit.Invariant b J) (hg : ∀ g, Keeps L g)
    {N : Tuning κ} (hp : F.Paid N F.bound)
    (hb : Balanced L) {r : J} (hdil : Dilates (moment L) F.ratio r)
    (hr : b.Printed L A F ((Trace.jet D M).diagram o η x))
    (t : Short.Leading (moment L) F.ratio γ (sample D M (fun z => (factor o η (x z))⁻¹)))
    (hk : 0 < k)
    (hn : ∀ i j, sample D M (fun z => (factor o η (x z))^(2*k)) *
      view L (Room.far F k i) (phi J j) = if i = j then 1 else 0)
    (hc : Center L F.ends.unit (sample D M (centerWeight o η x)))
    (hO : Remote F O) (I : Fin 2 → Atom ι F u) (c : Fin 2) (n : ℕ) :
    sample D M ((Atom.orbit I c).shrunken o η x O n) =
      sample D M (fun z => observe h o x O z
        (h.replacement p o k n c (x z) (Orbit.project (fun i => (I i).input η z)))) := by
  obtain ⟨V,hV,hv⟩ := b.socket L A h p hO
  have hw := external h p s hx hx₀ (Atom.orbit I) O c hp hb t
    (orbit_color I (Trace.jet D M) h.fit he hd hs hi hg hn) hc (center b L A h p)
    (probe he hd hdil h p hr hk) hV (link he hd hdil h p hr hO hv)
  have hI : AnalyticAt ℝ (fun z i => (Atom.orbit I i).input η z) 0 :=
    AnalyticAt.pi fun i => (Atom.orbit I i).input_analytic η
  have ho : AnalyticAt ℝ (observe h o x O) 0 :=
    (pairing_analytic h.fit.one h.upper η O o _).comp hx
  have hh := h.replace_reading s hx hx₀ hI ho hw n
  rw [inv_pow,inv_smul_smul₀ (pow_ne_zero _ h.radius.ne')] at hh
  simp only [Orbit.project_input]
  exact (read_shrink h hdil hr hO hv hx (Atom.orbit I c) n).trans hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end

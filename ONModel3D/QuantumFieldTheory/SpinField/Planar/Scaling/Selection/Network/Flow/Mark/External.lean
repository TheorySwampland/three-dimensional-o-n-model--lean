module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Sample

/-! The sampled local pairing for any finite analytic combination of atoms, with an older marked exterior allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Letter.Period Letter.Period.Magnetic Germ Slot

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [DecidableEq ι] {F : Frame κ} {u γ Δ : ℝ} {η : Wide}
    {o : F.Tables} {k : ℕ} {D : ι → MvPowerSeries ι ℝ} {M : ℕ}
    {x : (ι → ℝ) → Table.Map F.Tone}
local notation "J" => Separated.Quotient D M

set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 2500 in
set_option maxHeartbeats 1600000 in
theorem external (h : Room F u η γ) (p : Placement F u)
    (s : SpectralWindow o η Δ γ) (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)
    (I : Fin 2 → Atom ι F u) (O : Family) (c : Fin 2)
    {L : Form J} {A : Module.End J (κ → J)} {ha : ∀ y, gram F L (A y) = y}
    {U : Local F u → Space J} {P : Fin 2 → Form J} {V : Form J}
    {N : Tuning κ} (hp : F.Paid N F.bound)
    (hb : Balanced L)
    (t : Short.Leading (moment L) F.ratio γ (sample D M (fun z => (factor o η (x z))⁻¹)))
    (hi : Color L F.ratio P (fun i => (I i).openState (Trace.jet D M) U)
      (sample D M (fun z => (factor o η (x z))^(2*k))))
    (hc : Center L F.ends.unit (sample D M (centerWeight o η x)))
    (hu : ∀ i, U (h.centerLeg p i) = word J (h.centerLeg p i).val)
    (hP : ∀ i, Linked L p (panel F L A ha) ((Trace.jet D M).diagram o η x) U
      (Room.far F k i) (P i))
    (hv : V ∈ outside L)
    (g : Linked L p (panel F L A ha) ((Trace.jet D M).diagram o η x) U O V) :
    h.Reads p o k D M x (fun z i => (I i).input η z) (observe h o x O) c
      (fun n => γ^n • V ((radial J F.ratio^n) ((I c).openState (Trace.jet D M) U))) := by
  refine sample_reads h p s hx hx₀ _ _ _ (panel_radial L h.fit A ha) hi hb t
    (fun i => ?_) hv ?_ ?_
  · rw [← Trace.jet_extract,Trace.scalar_one (R := J)]
    exact (I i).record h p o _ hp hx hx₀ _ (hP i)
  · rw [← Trace.jet_extract,Trace.scalar_one (R := J)]
    exact (I c).record h p o _ hp hx hx₀ _ g
  exact center_read (t := Trace.jet D M) h p s.gauge hx hx₀ hc hv g.observation hu c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Replacement

/-! Verify the local pairing criterion on a stationary quotient by evaluating the two probes and the chosen exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Letter.Period Letter.Period.Magnetic Germ Slot

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [DecidableEq ι] {F : Frame κ} {u γ Δ : ℝ} {η : Wide}
    {o : F.Tables} {k : ℕ} {D : ι → MvPowerSeries ι ℝ} {M : ℕ}
    {x : (ι → ℝ) → Table.Map F.Tone}
local notation "RingJet" => Separated.Quotient D M

abbrev Form (R : Type) [CommRing R] := Space R →ₗ[R] R

private theorem scalar_one {R : Type} [CommRing R] [Algebra ℝ R] (c : ℝ) :
    c • (1 : R) = algebraMap ℝ R c := by rw [Algebra.smul_def,mul_one]

set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 2500 in
theorem frequency_sample
    (D : ι → MvPowerSeries ι ℝ) (M : ℕ) (s : SpectralWindow o η Δ γ)
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width) :
    sample D M (frequency o η γ x) =
      (γ • (1 : Separated.Quotient D M)) * sample D M (fun z => (factor o η (x z))⁻¹) := by
  unfold frequency
  rw [sample_mul D M (show AnalyticAt ℝ (fun _ : ι → ℝ => γ) 0 from analyticAt_const)
    (s.decay hx hx₀),sample_const]

set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 2500 in
set_option maxHeartbeats 1600000 in
theorem sample_reads (h : Room F u η γ) (p : Placement F u)
    (s : SpectralWindow o η Δ γ) (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)
    (I : (ι → ℝ) → Fin 2 → Mass F u) (O : (ι → ℝ) → Mass F u →L[ℝ] ℝ) (c : Fin 2)
    {L : Form RingJet} {a : Chain κ RingJet (Space RingJet)} {P : Fin 2 → Form RingJet}
    {w : Fin 2 → Space RingJet} {V : Form RingJet}
    (ha : Radial (J := RingJet) L F.ratio a)
    (hi : Color (J := RingJet) L F.ratio P w (sample D M (fun z => (factor o η (x z))^(2*k))))
    (hb : Balanced (J := RingJet) L)
    (t : Short.Leading (moment (J := RingJet) L) F.ratio γ (sample D M (fun z => (factor o η (x z))⁻¹)))
    (hp : ∀ i, sampleRecord D M (h.display p o x (fun z => I z i) (h.probe o k i ∘ x)) =
      (a.weighted (γ • (1 : RingJet))).record (w i) (P i))
    (ho : V ∈ outside (J := RingJet) L)
    (hv : sampleRecord D M (h.display p o x (fun z => I z c) O) =
      (a.weighted (γ • (1 : RingJet))).record (w c) V)
    (hφ : sample D M (fun z => O z (h.phi p o c (x z))) = V (phi RingJet c)) :
    h.Reads p o k D M x I O c (fun n => γ^n • V ((radial RingJet F.ratio^n) (w c))) := by
  have hf := frequency_sample D M s hx hx₀
  rw [scalar_one (R := RingJet)] at hf
  simp only [scalar_one (R := RingJet)] at hp hv
  have he := expands_sample D M (s.expanding hx₀)
  rw [hf] at he
  obtain ⟨b,hr⟩ := reduction (J := RingJet) ha hi hb t he
  obtain ⟨y,q,hy⟩ := hr c V ho
  refine ⟨b,y,q,fun i => ?_,?_⟩
  · obtain ⟨z,r,hz⟩ := hr i _ (hi.exterior i)
    refine ⟨z,r,(fun n => γ^n • P i ((radial RingJet F.ratio^n) (w i))),_,?_,hi.normal b i⟩
    apply Mark.forward
    rw [hp,hf]
    exact hz
  apply Mark.forward
  rw [hv,hf,hφ]
  exact hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end

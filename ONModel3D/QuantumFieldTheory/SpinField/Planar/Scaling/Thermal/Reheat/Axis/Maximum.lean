module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Channel

/-! A maximizing trace stays constant on its orbit. A supporting
magnetic power on the orbit closure then detects a zero, so the
trace vanishes on the whole infrared endpoint set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open Equator.Rigid (Network axialSpectrum)
open Equator.Rigid.Special.Axis.Transfer (Windows)
open scoped Topology

variable {S : LatticeFamily} {P Q : FieldLaw 2} {G : ℝ → ℝ} {η c C : ℝ}
    {A : FieldLaw 2 → ℝ}
    {E : FieldLaw 2 → Type*} [∀ Q, NormedAddCommGroup (E Q)]
    [∀ Q, InnerProductSpace ℂ (E Q)] [∀ Q, CompleteSpace (E Q)]
    {N : ∀ Q, ℝ → Network (E Q)} {Y : ∀ Q, ℝ → (ℝ → ℝ) → E Q}

theorem TraceWindow.nonneg (h : TraceWindow A Q (N Q)) (ho : Orbit P G η)
    (hQ : Q ∈ Infrared.cluster P G) : 0 ≤ A Q := by
  have hh := h.value 1 one_pos
  rw [one_pow,inv_one,one_mul,Real.log_one,ho.action_zero hQ] at hh
  exact hh ▸ integral_nonneg fun _ => (Real.exp_pos _).le

theorem vanishing (hS : IsRawField S) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (ho : Orbit P G η) (hsub : Infrared.cluster P G ⊆ family S)
    (ha : ContinuousOn A (Infrared.cluster P G))
    (ht : ∀ Q ∈ Infrared.cluster P G, Nonempty (TraceWindow A Q (N Q)))
    (hm : ∀ Q ∈ Infrared.cluster P G, Windows (axialSpectrum Q) (N Q) (Y Q))
    (hz : ∀ Q ∈ Infrared.cluster P G, ∀ Δ : ℝ, 1/2 < Δ → Δ < 3/4 →
      (∀ r > (0:ℝ), profile Q r = r ^ (-2*Δ)) → A Q = 0)
    (hQ : Q ∈ Infrared.cluster P G) : A Q = 0 := by
  obtain ⟨B,hB,hmax⟩ := ho.isCompact.exists_isMaxOn ⟨Q,hQ⟩ ha
  obtain ⟨w⟩ := ht B hB
  have he := w.constant ho hB (fun s => hmax (ho.invariant hB s))
  obtain ⟨R,hR,s,q,hs,hlo,hhi,hy,hbd⟩ :=
    support hS hg ho.strict.gap hc hC ho hsub hB
  have hl := magnetic_power hS hg ho.strict.gap hc hC (hsub hR)
    (one_pos.trans hlo) hy hbd (hm R hR)
  have hp (r : ℝ) (hr : 0 < r) : profile R r = r ^ (-2 * (q / 2)) := by
    rw [component R hr,hl r hr,← mul_assoc,← component R one_pos,
      (ho.cluster_strict hR).1,one_mul,show -2 * (q / 2) = -q by ring]
  have hz' := hz R hR (q/2) (by linarith only [hlo]) (by linarith only [hhi]) hp
  have hin : Tendsto (fun i => action (s i) B) atTop (𝓝[Infrared.cluster P G] R) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs,.of_forall fun i => ho.invariant hB (s i)⟩
  have hlim : Tendsto (fun _ : ℕ => A B) atTop (𝓝 0) := by
    simpa only [Function.comp_def,he,hz'] using (ha R hR).tendsto.comp hin
  obtain ⟨u⟩ := ht Q hQ
  exact le_antisymm ((hmax hQ).trans_eq (tendsto_nhds_unique tendsto_const_nhds hlim))
    (u.nonneg ho hQ)

theorem endpoint (hS : IsRawField S) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (ho : Orbit P G η) (hsub : Infrared.cluster P G ⊆ family S)
    (ha : ContinuousOn A (Infrared.cluster P G))
    (ht : ∀ Q ∈ Infrared.cluster P G, Nonempty (TraceWindow A Q (N Q)))
    (hm : ∀ Q ∈ Infrared.cluster P G, Windows (axialSpectrum Q) (N Q) (Y Q))
    (hz : ∀ Q ∈ Infrared.cluster P G, A Q = 0 ↔ ∃ Δ : ℝ, Scales Q Δ)
    (hw : ∀ Q ∈ Infrared.cluster P G, ∀ Δ : ℝ, 1/2 < Δ → Δ < 3/4 →
      (∀ r > (0:ℝ), profile Q r = r ^ (-2*Δ)) →
        Scales Q Δ ∧ Conformal (componentKernel Q) Δ)
    (hQ : Q ∈ Infrared.cluster P G) : ∃ Δ, Scales Q Δ ∧ Conformal (componentKernel Q) Δ := by
  have hzero := vanishing hS hg hc hC ho hsub ha ht hm
    (fun R hR d hl hu hp => (hz R hR).mpr ⟨d,(hw R hR d hl hu hp).1⟩) hQ
  obtain ⟨Δ,hs⟩ := (hz Q hQ).mp hzero
  obtain ⟨_,_,hl⟩ := ho.realize hQ
  obtain ⟨hlo,hhi⟩ := ho.dimension hl hs
  exact ⟨Δ,hw Q hQ Δ hlo hhi (ho.power hQ hs)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

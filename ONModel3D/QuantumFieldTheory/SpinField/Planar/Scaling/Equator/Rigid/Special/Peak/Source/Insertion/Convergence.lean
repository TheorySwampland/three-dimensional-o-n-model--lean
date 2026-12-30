module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Remainder

/-! The subtracted densities converge in the integral, including
when the second lattice site moves. The limit is an ordinary
integrable remainder and the measured plateau value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Cap
open Equator.Quiet.Sphere (chord)

variable {ε C : ℝ} {H : ℕ → Chart} {K b : Point 2 → ℝ} {z : Point 2}

theorem integral_regularPart
    (hε : 0 < ε) (hC : 0 ≤ C)
    (hr : ∀ n, (H n).Regular ∧ (H n).Estimate ε C ∧ ε ≤ chord 0 (H n).center)
    (hp : Tendsto (fun n => (H n).center) atTop (𝓝 z))
    (hk : ∀ q ∈ offSites z, Tendsto (fun n => (H n).kernel q) atTop (𝓝 (K q)))
    (hb : ContDiff ℝ 1 b) (hB : ∃ B, ∀ q, |b q| ≤ B) (h₀ : b 0 = 0) :
    Integrable (regularPart ε b z K) ∧
      Tendsto (fun n => ∫ q, regularPart ε b (H n).center (H n).kernel q)
        atTop (𝓝 (∫ q, regularPart ε b z K q)) := by
  obtain ⟨B, hB⟩ := hB
  let F (n : ℕ) := regularPart ε b (H n).center (H n).kernel
  let G (n : ℕ) := control ε C b (H n).center
  have hi (n : ℕ) : Integrable (F n) := (hr n).1.integrable ε hb.continuous
  have hj := control_integrable hb hB h₀ ε C
  have hf : ∀ᵐ q ∂volume, Tendsto (fun n => F n q) atTop (𝓝 (regularPart ε b z K q)) := by
    filter_upwards [volume.ae_ne 0, volume.ae_ne z] with q hq hq'
    have ht := (hb.continuous.tendsto z).comp hp
    exact (tendsto_const_nhds.sub (ht.mul_const (plateau ε q))).mul (hk q ⟨hq, hq'⟩)
  have hg : ∀ᵐ q ∂volume, Tendsto (fun n => G n q) atTop (𝓝 (control ε C b z q)) := by
    filter_upwards [volume.ae_ne z] with q hq
    exact (control_continuous hb.continuous ε C hq).tendsto.comp hp
  have he (n : ℕ) : ∀ᵐ q ∂volume, |F n q| ≤ G n q :=
    (hr n).2.1.dominated hε hC (hr n).2.2 b
  have hu : ∀ᵐ q ∂volume, |regularPart ε b z K q| ≤ control ε C b z q := by
    filter_upwards [hf, hg, ae_all_iff.mpr he] with q hf' hg' he'
    exact le_of_tendsto_of_tendsto hf'.abs hg' (.of_forall he')
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable) hf
  have hv := (hj z).mono' hm (by simpa only [Real.norm_eq_abs] using hu)
  exact ⟨hv, dominated_moving (.of_forall fun n => ⟨hi n, hj _⟩) hv (hj z)
    (.of_forall he) hu hf hg (((control_mass hb hB h₀ ε C).tendsto z).comp hp)⟩

theorem distribution_limit {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → Chart}
    {v m : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hz : ε < chord 0 z)
    (hr : ∀ᶠ i in l, (A i).Regular ∧ (A i).Estimate ε C)
    (hp : Tendsto (fun i => (A i).center) l (𝓝 z))
    (hk : TendstoLocallyUniformlyOn (fun i => (A i).kernel) K l (offSites z))
    (hb : ContDiff ℝ 1 b) (hB : ∃ B, ∀ q, |b q| ≤ B) (h₀ : b 0 = 0)
    (hv : Tendsto (fun i => (A i).value b) l (𝓝 v))
    (hm : Tendsto (fun i => (A i).value (plateau ε)) l (𝓝 m)) :
    Integrable (regularPart ε b z K) ∧ v = b z * m + ∫ q, regularPart ε b z K q := by
  have hu := ((smooth_chord 0).continuous.tendsto z).comp hp
  have ha : ∀ᶠ i in l, (A i).Regular ∧ (A i).Estimate ε C ∧ ε ≤ chord 0 (A i).center := by
    filter_upwards [hr, hu.eventually (Ioi_mem_nhds hz)] with i hi h
    exact ⟨hi.1, hi.2, le_of_lt h⟩
  obtain ⟨j, hj, hl, he⟩ := kernel_sequence ha (hp.prodMk_nhds (hv.prodMk_nhds hm)) hk
  have ht := hl.fst_nhds
  obtain ⟨hi, hh⟩ := integral_regularPart (H := A ∘ j) hε hC hj ht he hb hB h₀
  refine ⟨hi, tendsto_nhds_unique hl.snd_nhds.fst_nhds
    ((((hb.continuous.tendsto z).comp ht).mul hl.snd_nhds.snd_nhds).add hh |>.congr ?_)⟩
  intro n
  exact ((hj n).1.subtract hb.continuous (plateau_smooth ε).continuous h₀ (plateau_first hε)
    (plateau_second hε ((half_lt_self hε).le.trans (hj n).2.2))).symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end

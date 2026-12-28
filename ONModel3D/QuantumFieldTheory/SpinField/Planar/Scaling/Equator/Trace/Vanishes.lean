module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact

/-! If the heat sum tends to zero, the measured Ward residual tends
to zero. Compactness is used solely to bound the remaining magnetic
coefficient along subsequences. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Trial

open Critical ConformalFieldTheory NonGaussian Filter
open UniqueCFT (timeWardVariation)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {t : Trial} {a : ℕ → Spacing} {k : ℕ → ℕ} {Q : FieldLaw 2}
    {n : ℕ} {l : Fin n → Fin 2} {f u v : Fin n → RealTest}

private theorem residual_of_limit (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ha : Vanishing a)
    (h₁ : t.Observed ν S p a (Word.probe p)) (h₂ : t.Observed ν S p a (Word.time l f))
    (hk : Tendsto k atTop atTop) (hh : Tendsto (fun j => (t.band (k j)).heat) atTop (𝓝 0))
    (hl : HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (a (k j))) Q)
    (hu : ∀ i x, u i x = timeWardVariation 0 (f i) x)
    (hv : ∀ i x, v i x = timeWardVariation 1 (f i) x) :
    Tendsto (fun j => Lattice.residual (law ν S (probeUnit ν S p) (a (k j))) p l f u v)
      atTop (𝓝 0) := by
  let Y (j : ℕ) := law ν S (probeUnit ν S p) (a (k j))
  have hs : Tendsto (Prod.snd : ℕ × ℕ → ℕ) (atTop.curry atTop) atTop :=
    tendsto_snd.mono_left curry_le_prod
  have hc := (Lattice.tendsto_insert hl l f (Motion.special.mark ∘ f)).comp hs
  have hd := (h₂.small hk hh).sub ((hc.div_const 2).mul (h₁.small hk hh))
  rw [mul_zero, sub_zero] at hd
  have ht : Tendsto (fun z : ℕ × ℕ => Lattice.residual (Y z.2) p l f u v)
      (atTop.curry atTop) (𝓝 0) := by
    refine hd.congr' ?_
    have hpos := ((Ratio.tendsto_atBot_of_vanishing ha).comp hk).eventually (probe_pos hν hS hp)
    filter_upwards [hs.eventually hpos] with z hz
    let T := t.sensor z.1 (k z.2)
    let b := T.diagonal ν S (probeUnit ν S p) (a (k z.2))
    have he := Word.measured ν hS hz hu hv l (b (Word.time l f)) (b (Word.probe p))
      (t.contact z.1 (k z.2))
    dsimp only [b, Function.comp_apply] at he
    rw [Sensor.drift_eq, Sensor.drift_eq] at he
    exact he.symm
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨s, hs⟩ := (eventually_curry_iff.mp (Metric.tendsto_nhds.mp ht ε hε)).exists
  exact hs

theorem Tests.vanishes (h : t.Tests ν S p a) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ha : Vanishing a)
    (hk : Tendsto k atTop atTop) (hh : Tendsto (fun j => (t.band (k j)).heat) atTop (𝓝 0)) :
    Lattice.Vanishes (fun j => law ν S (probeUnit ν S p) (a (k j))) p := by
  intro n hn he l
  obtain ⟨x, U, hx, hU, hw⟩ := h.2 n hn he l
  refine ⟨x, U, hx, hU, ?_⟩
  intro f hf hd hu u v h₁ h₂
  refine tendsto_of_subseq_tendsto fun m hm => ?_
  have hv : Vanishing (a ∘ k ∘ m) := ha.comp (hk.comp hm)
  obtain ⟨i, Q, hi, hl, _⟩ := probe_extract hν hS hp hv
  exact ⟨i, residual_of_limit hν hS hp ha h.1 (hw f hf hd hu)
    (hk.comp (hm.comp hi.tendsto_atTop)) (hh.comp (hm.comp hi.tendsto_atTop)) hl h₁ h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Trial

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Moving

/-! Moving radii yield the thermal unit on one realizing sequence.
Flooring the second radius is harmless by antitonicity of the projection
norm and calibration on the entire integer axis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {u : ℕ → ℕ}
    {hS : IsRawField S} {f : RealTest} {hup : ∀ i, 0 < u i}
    {L : Line Q} {s : Set ℝ} {a e : ℝ}

theorem Realizes.moving_D (h : Realizes ν hS f hup L)
    (hν : IsFreeBoundaryState betaChi ν)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) (hd : L.Dimension e) (ha : 0 < a)
    {v : ℕ → ℝ} (hv : Tendsto (fun i => v i / u i) atTop (𝓝 a)) :
    Tendsto (fun i => D ν (v i) / D ν (u i)) atTop (𝓝 (a ^ (-e))) := by
  have ht := (Real.continuousAt_rpow_const a (-e) (.inl ha.ne')).tendsto
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hb : ∀ᶠ b in 𝓝[>] a, x < b ^ (-e) :=
      (ht.mono_left nhdsWithin_le_nhds).eventually_const_lt hx
    obtain ⟨b,hb₁,hb₂⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and hb).exists
    have hba : a < b := hb₁
    filter_upwards [hv.eventually_lt_const hba,
      (h.scale_D hν hc hd (ha.trans hba)).eventually_const_lt hb₂] with i h₁ h₂
    exact h₂.trans_le (div_le_div_of_nonneg_right
      (D_antitone hν ((div_lt_iff₀ (Nat.cast_pos.mpr (hup i))).mp h₁).le) (D_pos hν _).le)
  · have hb : ∀ᶠ b in 𝓝[<] a, b ^ (-e) < x :=
      (ht.mono_left nhdsWithin_le_nhds).eventually_lt_const hx
    obtain ⟨b,hb₁,hb₂⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ha)).and hb).exists
    filter_upwards [hv.eventually_const_lt hb₁.2,
      (h.scale_D hν hc hd hb₁.1).eventually_lt_const hb₂] with i h₁ h₂
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (D_antitone hν ((lt_div_iff₀ (Nat.cast_pos.mpr (hup i))).mp h₁).le) (D_pos hν _).le) h₂

theorem Realizes.scale (h : Realizes ν hS f hup L)
    (hν : IsFreeBoundaryState betaChi ν) (hu : Tendsto u atTop atTop)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) (hd : L.Dimension e)
    (hp : Tendsto (fun n : ℕ => Unit.p ν n / D ν n) atTop (𝓝 1)) :
    Unit.Scale ν u e := by
  intro a ha
  have hv := (tendsto_nat_floor_mul_div_atTop ha.le).comp
    (tendsto_natCast_atTop_atTop.comp hu)
  have ht := ((hp.comp ((tendsto_nat_floor_mul_atTop _ ha).comp hu)).mul
    (h.moving_D hν hc hd ha hv)).div (hp.comp hu) one_ne_zero
  rw [one_mul, div_one] at ht
  refine ht.congr fun i => ?_
  simp only [Function.comp_apply, Pi.div_apply, div_mul_div_cancel₀ (D_pos hν _).ne',
    div_div_div_cancel_right₀ (D_pos hν _).ne']

theorem Predicts.onClusters (h : Predicts ν hS f s) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) : Unit.OnClusters ν S f s := by
  intro u hup Q hu hc
  obtain ⟨L,hL,hb⟩ := h u hup Q hu hc
  obtain ⟨e,he⟩ := hL.dimension hν hc.1
  exact ⟨e,hb e he,hL.scale hν hu.tendsto_atTop hc.1 he (h.calibration hν hf)⟩

/-- The coefficient at the selected magnetic law is unchanged even
for a moving lattice radius. -/
theorem Predicts.moving (h : Predicts ν hS f s) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hu : StrictMono u)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q) :
    ∃ (L : Line Q) (e : ℝ), L.Dimension e ∧ e ∈ s ∧ Realizes ν hS f hup L ∧
      ∀ (v : ℕ → ℕ) (a : ℝ), 0 < a →
        Tendsto (fun i => (v i : ℝ) / u i) atTop (𝓝 a) →
        Tendsto (fun i => Unit.p ν (v i) / Unit.p ν (u i)) atTop (𝓝 (a ^ (-e))) := by
  obtain ⟨L,hL,hb⟩ := h u hup Q hu hc
  obtain ⟨e,he⟩ := hL.dimension hν hc.1
  have hs := hL.scale hν hu.tendsto_atTop hc.1 he (h.calibration hν hf)
  exact ⟨L,e,he,hb e he,hL,fun _ _ ha hv => hs.moving hν hu.tendsto_atTop ha hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

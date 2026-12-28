module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Adjustment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reading

/-! Along the actual heated rows a moving, bounded logarithmic shift
has the same field limit as its limiting fixed shift. Only convergence
at one fixed aperture is tested on each realization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
  {G : ℝ → ℝ} {η c C t : ℝ} {v : ℕ → ℕ} {s : ℕ → ℝ}
  {U : ℝ → ℝ → ℝ} {f : FieldLaw 2 → ℝ}

private theorem shifted_row (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G) (hp : 0 < G (Real.exp t))
    (hv : Tendsto v atTop atTop) (hb : ∀ i, coupling T q u (v i) ∈ Set.Icc (betaChi / 2) betaChi) :
    Realization S (fun i => ⟨_, hb i⟩)
      (fun i => zoomMesh _ (Real.exp_pos t) (reciprocal _ (h.pos (v i))))
      (fun i => zoomUnit (probeUnit ν S p (reciprocal _ (h.pos (v i)))) hp) (flow P G t) := by

  have hw := zoom_limit (G := G) hS h (Real.exp_pos t) hp
  refine ⟨(zoomMesh_vanishing (vanishing_reciprocal h.strict h.pos) (Real.exp_pos t)).comp hv,
    ?_, (zoom_unit_limit h hl (Real.exp_pos t) hp).comp hv, hw.1.comp hv, ?_⟩
  · have hm := (hz.comp hv).const_mul (Real.exp t)
    rw [mul_zero] at hm
    refine hm.congr fun i => ?_
    simp only [Function.comp_apply, zoomMesh, Dilation.mesh, reciprocal, mul_inv,
      inv_inv, rate, coupling, mul_assoc]
  · intro n g
    obtain ⟨hi, hi', ht⟩ := hw.2 n g
    exact ⟨hi, fun i => hi' (v i), ht.comp hv⟩

private theorem mesh_ratio (ht : Tendsto s atTop (𝓝 t)) (a : ℕ → Spacing) :
    Tendsto (fun i => (zoomMesh _ (Real.exp_pos (s i)) (a i)).val /
      (zoomMesh _ (Real.exp_pos t) (a i)).val) atTop (𝓝 1) := by
  have hexp := (Real.continuous_exp.tendsto t).comp ht
  have hm := (hexp.inv₀ (Real.exp_pos _).ne').div_const (Real.exp t)⁻¹
  rw [div_self (inv_pos.mpr (Real.exp_pos t)).ne'] at hm
  exact hm.congr fun i => (mul_div_mul_right _ _ (a i).property.ne').symm

private theorem time_at (h : HeatedLimit ν S p T q u Q P) (i : ℕ) (r : ℝ) :
    -Real.log (zoomMesh _ (Real.exp_pos r) (reciprocal _ (h.pos i))).val = clock u i + r := by
  have hu : 0 < (u i : ℝ) := Nat.cast_pos.mpr (h.pos i)
  simp only [zoomMesh, Dilation.mesh, reciprocal, clock,
    Real.log_mul (inv_pos.mpr (Real.exp_pos r)).ne' (inv_pos.mpr hu).ne',
    Real.log_inv, Real.log_exp]
  ring

theorem Reading.moving (hr : Reading S U f) (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G) (ho : Orbit P G η)
    (hg : Growth η c C) (hc : 0 < c) (hv : Tendsto v atTop atTop)
    (ht : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun i => U (coupling T q u (v i)) (clock u (v i) + s i))
      atTop (𝓝 (f (flow P G t))) := by
  have hβ : ∀ᶠ i in atTop, coupling T q u i ∈ Set.Icc (betaChi / 2) betaChi :=
    eventually_band hT hq h.strict.tendsto_atTop
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨ψ, hψ, hb⟩ := exists_seq_forall_of_frequently ((hv.comp hφ).eventually hβ).frequently
  have hv' := (hv.comp hφ).comp hψ
  have ht' := ht.comp (hφ.comp hψ)
  have hx := shifted_row hS h hz hl (ho.strict.positive _ (Real.exp_pos t)) hv' hb
  obtain ⟨k, _, hd⟩ := hx.change_mesh hS hg ho.strict.gap hc
    (mesh_ratio ht' (fun i => reciprocal _ (h.pos (v (φ (ψ i))))))
  refine ⟨ψ ∘ k, (hr _ _ _ _ hd).congr fun i => ?_⟩
  simp only [Function.comp_apply, time_at h]

theorem Reading.uniform (hr : Reading S U f) (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G) (ho : Orbit P G η)
    (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C) :
    TendstoLocallyUniformly (fun i r => U (coupling T q u i) (clock u i + r))
      (fun r => f (flow P G r)) atTop := by
  have hm := ho.flow_mem hS h hT hq hz hl hg hc
  let p₀ : ↥(family S) := ⟨_, hm 0⟩
  have he : Continuous (fun r => action r p₀.val) :=
    (hg.joint_action ho.strict.gap hc hC hS).comp
      (f := fun r : ℝ => (p₀, r)) (continuous_const.prodMk continuous_id)
  have hf : Continuous (fun r => f (flow P G r)) := by
    have ht := (hr.continuousOn hS hg ho.strict.gap hc).comp_continuous he
      (fun r => hg.action_mem ho.strict.gap hc hC hS p₀.property r)
    simpa only [Function.comp_def, p₀, ho.action_flow, zero_add] using ht
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun r => ?_
  apply tendsto_of_seq_tendsto
  intro w hw
  exact (((hf.tendsto r).comp hw.snd).prodMk_nhds
    (hr.moving hS h hT hq hz hl ho hg hc hw.fst hw.snd)).mono_right (nhds_le_uniformity _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

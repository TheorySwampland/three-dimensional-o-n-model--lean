module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! A contact test on the whole heated family. The averaging identities
only have to hold inside the physical length window. A separate bound
at all times follows from compactness at each fixed aperture. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Equator.Window (Secant table arm)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
  {G : ℝ → ℝ} {η c C z : ℝ} {M : ℝ → ℝ × ℝ → ℝ}
  {U : ℝ → ℕ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ} {f : ℕ → FieldLaw 2 → ℝ}
  {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {x y : Ω → ℝ}

theorem fixed_of_reading (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G) (ho : Orbit P G η)
    (hg : Growth η c C) (hc : 0 < c)
    (hM : ∃ᶠ k in atTop, ∃ F, Reading S (fun β => table (M β) z k) F) :
    FixedAperture (reading (M ∘ coupling T q u) z (clock u)) := by

  apply hM.mono
  rintro k ⟨F, hF⟩
  obtain ⟨B, hB⟩ := (hg.compact_family ho.strict.gap hc hS).bddAbove_image
    (hF.continuousOn hS hg ho.strict.gap hc).abs
  refine ⟨B + 1, fun s => ?_⟩
  have hle : |F (flow P G s)| ≤ B :=
    hB ⟨_, ho.flow_mem hS h hT hq hz hl hg hc s, rfl⟩
  exact (hF.moving hS h hT hq hz hl ho hg hc tendsto_id
    (tendsto_const_nhds (x := s))).abs.eventually_le_const (hle.trans_lt (lt_add_one _))

theorem Average.of_window (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hu : Tendsto u atTop atTop) (hp : ∀ i, 0 < u i)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hA : ∀ᶠ k in atTop, ∀ᶠ t in atTop, ∀ β ∈ Set.Icc (betaChi / 2) betaChi,
      Real.exp t * m β ≤ 1 →
      let v := fun w => U β k (t + x w) + U β k (t + y w)
      Integrable v ρ ∧ g β (arm k) t = ∫ w, v w ∂ρ) :
    Average ρ x y (U ∘ coupling T q u) (g ∘ coupling T q u) (clock u) := by
  have ht : Tendsto (clock u) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hu)
  filter_upwards [hA] with k hk a b
  obtain ⟨L, hL⟩ := eventually_atTop.mp hk
  have hm := hz.const_mul (Real.exp b)
  rw [mul_zero] at hm
  filter_upwards [(tendsto_atTop_add_const_right atTop a ht).eventually_ge_atTop L,
    eventually_band hT hq hu, hm.eventually_le_const zero_lt_one] with i hi hb hle s hs
  refine hL (clock u i + s) (hi.trans (add_le_add le_rfl hs.1)) _ hb ?_
  rw [Real.exp_add, clock, Real.exp_log (Nat.cast_pos.mpr (hp i)), mul_comm _ (Real.exp s),
    mul_assoc]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs.2)
    (mul_nonneg (Nat.cast_nonneg _) (m_nonneg (Length.in_band hb)))).trans hle

theorem Contact.of_readings [IsProbabilityMeasure ρ] {R a B : ℝ}
    (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G) (ho : Orbit P G η)
    (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (hx : Measurable x) (hy : ∀ᵐ w ∂ρ, |x w| ≤ R ∧ |y w| ≤ R)
    (ha : 0 < a)
    (hs : ∀ β ∈ Set.Icc (betaChi / 2) betaChi, Secant (M β) (g β) z a B)
    (hM : ∃ᶠ k in atTop, ∃ F, Reading S (fun β => table (M β) z k) F)
    (hA : ∀ᶠ k in atTop, ∀ᶠ t in atTop, ∀ β ∈ Set.Icc (betaChi / 2) betaChi,
      Real.exp t * m β ≤ 1 →
      let v := fun w => U β k (t + x w) + U β k (t + y w)
      Integrable v ρ ∧ g β (arm k) t = ∫ w, v w ∂ρ)
    (hU : ∀ᶠ k in atTop, Reading S (fun β => U β k) (f k)) :
    Contact T q u P G f := by
  exact ⟨Ω, _, ρ, inferInstance, x, y, R, z, a, B, M, g, U, hx, hy, ha, hs,
    fixed_of_reading hS h hT hq hz hl ho hg hc hM,
    Average.of_window hT hq h.strict.tendsto_atTop h.pos hz hA,
    hU.mono fun _ h' => h'.uniform hS h hT hq hz hl ho hg hc hC⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Bound

/-! Joint removal of the translation of the probe and of the
regularization of the moving pole. The contact term and the
integrable part are treated separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open Motion
open scoped Topology

open Insertion (regularPart plateau)
open Equator.Quiet.Sphere renaming weight → density

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : Kernel} {m : Point 2 → ℝ} {F : PairField} {d T ε C n : ℝ}
    {u : X → ℝ} {l : Filter ι} [l.IsCountablyGenerated] {a : ι → X → Point 2} {ρ : ι → ℝ}

omit [IsFiniteMeasure μ] [l.IsCountablyGenerated] in
private theorem diagonal_limit (n : ℝ)
    (hu : ∀ᵐ x ∂μ, u x ∈ Icc (0 : ℝ) 1)
    (ht : ∀ x, Tendsto (fun i => a i x) l (𝓝 0)) (hρ : Tendsto ρ l (𝓝 0)) (m : Point 2 → ℝ) :
    ∀ᵐ v ∂μ.prod volume, Tendsto (fun i => massAt m n (ρ i) u (a i) v)
      l (𝓝 (massAt m n 0 u 0 v)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu] with v hv
  have hp := near_denominator (q := v.2) (z := v.2) hv (by simp)
  exact (speed_limit n hρ (ht v.1) hp).mul_const _

omit [l.IsCountablyGenerated] in
private theorem interior_limit (μ : Measure X) [IsFiniteMeasure μ] (K : Kernel) (ε n : ℝ)
    (hu : Measurable u) (he : ∀ᵐ x ∂μ, u x ∈ Icc (0 : ℝ) 1)
    (ht : ∀ x, Tendsto (fun i => a i x) l (𝓝 0)) (hρ : Tendsto ρ l (𝓝 0)) :
    ∀ᵐ v ∂(μ.prod volume).prod volume, Tendsto (fun i => partAt K ε n (ρ i) u (a i) v)
      l (𝓝 (partAt K ε n 0 u 0 v)) := by
  have hg : ∀ᵐ p ∂μ.prod (volume : Measure (Point 2)), u p.1 ∈ Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae he
  have hm := pole_measurable hu (measurable_zero : Measurable (0 : X → Point 2))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hg, chord_range_ae hm] with v hv hs
  have hp : 0 < denominator v.1.2 v.2 (u v.1.1) :=
    denominator_pos (by simpa only [poleAt, Pi.zero_apply, add_zero] using hs.2)
  have hp' := near_denominator (q := v.2) (z := v.2) hv (by simp)
  exact ((speed_limit n hρ (ht v.1.1) hp).sub
    ((speed_limit n hρ (ht v.1.1) hp').mul_const (plateau ε v.1.2))).mul_const _

theorem Representation.amount_limit (h : Representation F d T ε C K m) (H : WindowBound n)
    (hu : Measurable u) (he : ∀ᵐ x ∂μ, u x ∈ Icc (0 : ℝ) 1)
    (ha : ∀ i, Measurable (a i)) (ht : ∀ x, Tendsto (fun i => a i x) l (𝓝 0))
    (hρ : Tendsto ρ l (𝓝 0))
    (hb : ∀ᶠ i in l, ρ i ∈ Icc (0 : ℝ) 1 ∧ ∀ᵐ x ∂μ, ‖a i x‖ ≤ H.δ) :
    Tendsto (fun i => amount μ K m ε n (ρ i) u (a i))
      l (𝓝 (amount μ K m ε n 0 u 0)) := by
  let ν := (μ.prod (volume : Measure (Point 2))).prod (volume : Measure (Point 2))
  let G (b : X → Point 2) := H.majorCost (fee C ε) (poleAt u b) Prod.snd
  have hi {b : X → Point 2} (hm : Measurable b) : Integrable (G b) ν :=
    H.majorCost_integrable (fee_integrable μ C ε) (pole_measurable hu hm) measurable_snd
  have h₀ : Measurable (0 : X → Point 2) := measurable_zero
  have hh : ∀ x, Tendsto (fun i => poleAt u (a i) x) l (𝓝 (poleAt u 0 x)) :=
    fun x => (tendsto_const_nhds.add (ht x.1)).const_smul (u x.1)
  have hz : ∀ᵐ x ∂μ, ‖(0 : X → Point 2) x‖ ≤ H.δ :=
    .of_forall fun _ => by simpa using H.gap.le
  have hr : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hm : Tendsto (fun i => ∫ v, G (a i) v ∂ν) l (𝓝 (∫ v, G 0 v ∂ν)) := by
    refine tendsto_const_nhds.congr fun i => ?_
    exact (H.majorCost_mass (fee_integrable μ C ε) (pole_measurable hu h₀) measurable_snd
      (pole_measurable hu (ha i))).symm
  refine Tendsto.add ?_ ?_
  · exact tendsto_integral_filter_of_dominated_convergence
      (fun v => H.K * (density 3 v.2 * C))
      (.of_forall fun i => (mass_measurable h.measured_mass hu (ha i) _ _).aestronglyMeasurable)
      (hb.mono fun _ hx => h.mass_bound H hx.1 he hx.2)
      (((density_integrable.comp_snd μ).mul_const C).const_mul H.K) (diagonal_limit n he ht hρ m)
  · exact Cap.dominated_moving
      (hb.mono fun i hx => ⟨h.part_integrable H hu (ha i) hx.1 he hx.2, hi (ha i)⟩)
      (h.part_integrable H hu h₀ hr he hz) (hi h₀)
      (hb.mono fun i hx => h.part_bound H hu (ha i) hx.1 he hx.2)
      (h.part_bound H hu h₀ hr he hz) (interior_limit μ K ε n hu he ht hρ)
      (H.majorCost_limit _ (pole_measurable hu h₀) _ hh) hm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal
end

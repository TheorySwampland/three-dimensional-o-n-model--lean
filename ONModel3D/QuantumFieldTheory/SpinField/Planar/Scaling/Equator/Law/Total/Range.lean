module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window.Probe
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! From fixed-law visits to uniform estimates on a full interval of
physical arm lengths. A small upper cutoff is chosen first. The
positive lower cutoff can then be chosen arbitrarily. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total

open Filter MeasureTheory Set Critical NonGaussian Orbit Potential
open Selection.Speed (spacing)
open Equator.Window (arm arm_tendsto table)
open Equator.Window.Pulse (OrderedArm)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {δ m : FieldLaw 2 → ℝ} {f : ℕ → FieldLaw 2 → ℝ}
  {G L : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {ε : ℝ}

def band (L : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (a b ε : ℝ) : Set Spacing :=
  {q | ∀ v ∈ Icc a b, |L v (-Real.log q.val) - X (-Real.log q.val)| < ε}

theorem band_visit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (T : Secant ν S p δ) (hlat : T.lattice = sample L X)
    (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (ho : ∀ᶠ s in atTop, OrderedArm (fun v => L v s)) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a → ∀ P ∈ fixed (clusterLaws ν S p) (timeAct p),
      band L X a b ε ∈ atBot ⊓ comap (law ν S (probeUnit ν S p)) (𝓝 P) := by
  obtain ⟨n, hn⟩ := (T.small.eventually_lt_const he).exists
  refine ⟨arm n, Real.exp_pos _, fun a ha P hP => ?_⟩
  obtain ⟨k, hk⟩ := ((arm_tendsto.mono_right nhdsWithin_le_nhds).eventually_le_const ha).exists
  let J := atBot ⊓ comap (law ν S (probeUnit ν S p)) (𝓝 P)
  have : J.IsCountablyGenerated := visit_countablyGenerated hν hS hp P
  have ht (i : ℕ) : Tendsto (sample L X i) J (𝓝 (T.field i P)) := by
    rw [← hlat]
    apply tendsto_of_seq_tendsto
    intro q hq
    obtain ⟨hv, hY⟩ := tendsto_inf.mp hq
    have hY' := tendsto_comap_iff.mp hY
    exact T.limit q P (tendsto_spacing_zero.comp hv) hY' i
  have htime : Tendsto (fun q : Spacing => -Real.log q.val) J atTop := by
    apply tendsto_of_seq_tendsto
    intro q hq
    exact Selection.Speed.tendsto_neg_log (tendsto_spacing_zero.comp (tendsto_inf.mp hq).1)
  have hneg : T.field k P ≤ 0 := by
    have hz := (hi.fixed_subset_equality hP).2 0
    rw [hP.2 0] at hz
    by_contra! h
    have h₀ := (ENNReal.ofReal_pos.mpr h).trans_le
      (le_iSup (fun j => ENNReal.ofReal (T.field j P)) k)
    exact ((T.pos_iff hP.1).mpr h₀).ne' hz
  change ∀ᶠ q in J, q ∈ band L X a (arm n) ε
  filter_upwards [(ht n).eventually_const_lt ((neg_lt_neg hn).trans_le (T.bound hP.1 n)),
    (ht k).eventually_lt_const (hneg.trans_lt he), htime.eventually ho] with q h₁ h₂ h₃ v hv
  have hv' : 0 < v := ha.trans_le hv.1
  exact abs_lt.mpr ⟨h₁.trans_le (sub_le_sub (h₃.secant hv' (Real.exp_pos _) hv.2) le_rfl),
    (sub_le_sub (h₃.secant (Real.exp_pos _) hv' (hk.trans hv.1)) le_rfl).trans_lt h₂⟩

def exceptional (L : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (a b ε w : ℝ) : Set ℝ :=
  {t | ∃ u : ℝ, |u| ≤ w ∧ ∃ v ∈ Icc a b, ε ≤ |L v (t + u) - X (t + u)|}

theorem exceptional_eq {F : Set (FieldLaw 2)} (hn : F.Nonempty) (a b ε w : ℝ) :
    exceptional L X a b ε w = Window.missed F (fun _ => band L X a b ε) w := by
  obtain ⟨P, hP⟩ := hn
  ext t
  have he (u : ℝ) : spacing (t + u) ∉ band L X a b ε ↔
      ∃ v ∈ Icc a b, ε ≤ |L v (t + u) - X (t + u)| := by
    simp [band, spacing, not_forall, and_assoc]
  constructor
  · rintro ⟨u, hu, hv⟩ _ _
    exact ⟨u, hu, (he u).mpr hv⟩
  · intro h
    obtain ⟨u, hu, hv⟩ := h P hP
    exact ⟨u, hu, (he u).mp hv⟩

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {x y : Ω → ℝ} {R : ℝ} {F : ℝ × ℝ → ℝ} {z c C B K H E : ℝ}

/-- With the lower cutoff fixed, every allowed arm and every time
shift in the window are controlled outside the same exceptional set.
No regularity in logarithmic time of either raw reading is used. -/
theorem pulse_density (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : ArmLimit ν S p L X f)
    (hl : Equator.Window.Pulse.Lattice L X B K H E) (hK : 0 ≤ K) (hH : 0 < H) (hE : 0 < E)
    (hx : Measurable x) (hxy : ∀ᵐ r ∂ρ, |x r| ≤ R ∧ |y r| ≤ R)
    (ha : Equator.Window.Pulse.Average L X G ρ x y) (hs : Equator.Window.Secant F G z c C)
    (hc : 0 < c) (hloc : Local (table F z)) {A : FieldLaw 2 → ℝ} {r : ℝ}
    (axis : Axis (clusterLaws ν S p) (timeAct p) (Potential.deficit f) A r) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a → ∀ w t₀ : ℝ, ∀ γ > (0 : ℝ),
      (∀ᶠ T in atTop, ∀ t ≥ t₀, Window.length (exceptional L X a b ε w) t T / T < γ) ∧
      ∀ s : ℝ, 0 < s → ∀ᶠ k : ℕ in atTop, ∀ t ≥ t₀,
        Window.count (exceptional L X a b ε w) s t k / k < γ := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨T, _, hlat⟩ := h.secant hl hK hH hE
  obtain ⟨_, hi, hu⟩ := of_pulse hν hS hp h hl hK hH hE hx hxy ha hs hc hloc
  have hn := (probe_evolution hν hS hp hi hu).fixed_nonempty
    (clusterLaws_compact hν hS hp) (cluster_nonempty hν hS hp) axis
  obtain ⟨b, hb, ht⟩ := band_visit hν hS hp T hlat hi hl.order he
  refine ⟨b, hb, fun a h₀ w t₀ γ hγ => ?_⟩
  rw [exceptional_eq hn]
  exact ⟨Window.probe_length hν hS hp hi hu axis (ht a h₀) w t₀ hγ,
    fun _ hstep => Window.probe_count hν hS hp hi hu axis (ht a h₀) w t₀ hstep hγ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window.Probe
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! Fixed fields from a forward budget for raw secants. Every fixed
field has zero extended slope. The convergence of signed secants to
zero is uniform on the fixed set, and the corresponding exceptional
lattice windows have zero density for every sufficiently late secant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total

open Critical NonGaussian Orbit Potential Filter MeasureTheory Set
open Selection.Speed (spacing)
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {δ D : FieldLaw 2 → ℝ} {r ε : ℝ}

theorem fixed_secants (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (H : Secant ν S p δ) (hb : LatticeBound H)
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r) :
    let F := fixed (clusterLaws ν S p) (timeAct p)
    F.Nonempty ∧ IsCompact F ∧
    (∀ P ∈ F, slope H.field P = 0 ∧ ∀ n, -H.loss n ≤ H.field n P ∧ H.field n P ≤ 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ P ∈ F, |H.field n P| < ε := by
  have := OrderedPhase.fieldLaw_t2Space 2
  intro F
  obtain ⟨hi, hu⟩ := probe_lattice hν hS hp H hb
  have hn : F.Nonempty := (probe_evolution hν hS hp hi hu).fixed_nonempty
    (clusterLaws_compact hν hS hp) (cluster_nonempty hν hS hp) a
  have hz (P : FieldLaw 2) (hP : P ∈ F) : slope H.field P = 0 := by
    have hzero := (hi.fixed_subset_equality hP).2 0
    rw [hP.2 0] at hzero
    by_contra hs
    exact ((H.pos_iff hP.1).mpr (pos_of_ne_zero hs)).ne' hzero
  have hlo (P : FieldLaw 2) (hP : P ∈ F) (n : ℕ) : H.field n P ≤ 0 := by
    by_contra! h
    have hu : ENNReal.ofReal (H.field n P) ≤ slope H.field P :=
      le_iSup (fun k => ENNReal.ofReal (H.field k P)) n
    exact (ENNReal.ofReal_pos.mpr h).not_ge (hu.trans_eq (hz P hP))
  refine ⟨hn, fixed_compact hν hS hp, fun P hP =>
    ⟨hz P hP, fun n => ⟨H.bound hP.1 n, hlo P hP n⟩⟩, fun ε he => ?_⟩
  filter_upwards [H.small.eventually_lt_const he] with n hn
  intro P hP
  exact abs_lt.mpr ⟨(neg_lt_neg hn).trans_le (H.bound hP.1 n), (hlo P hP n).trans_lt he⟩

def failures (H : Secant ν S p δ) (n : ℕ) (L ε : ℝ) : Set ℝ :=
  {t | ∃ u : ℝ, |u| ≤ L ∧ ε ≤ |H.lattice n (spacing (t + u))|}

theorem sparse_secants (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (H : Secant ν S p δ) (hb : LatticeBound H)
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ L t₀ : ℝ, ∀ γ > (0 : ℝ),
      (∀ᶠ T in atTop, ∀ t ≥ t₀, Window.length (failures H n L ε) t T / T < γ) ∧
      ∀ s : ℝ, 0 < s → ∀ᶠ k : ℕ in atTop, ∀ t ≥ t₀, Window.count (failures H n L ε) s t k / k < γ := by
  obtain ⟨hi, hu⟩ := probe_lattice hν hS hp H hb
  obtain ⟨⟨Q, hQ⟩, _, _, ht⟩ := fixed_secants hν hS hp H hb a
  filter_upwards [ht ε he] with n hn
  intro L t₀ γ hγ
  let V (_ : FieldLaw 2) := {x : Spacing | |H.lattice n x| < ε}
  have hV : ∀ P ∈ fixed (clusterLaws ν S p) (timeAct p),
      V P ∈ atBot ⊓ comap (law ν S (probeUnit ν S p)) (𝓝 P) := by
    intro P hP
    have := visit_countablyGenerated hν hS hp P
    have hlim : Tendsto (H.lattice n) (atBot ⊓ comap (law ν S (probeUnit ν S p)) (𝓝 P))
        (𝓝 (H.field n P)) := by
      apply tendsto_of_seq_tendsto
      intro x hx
      obtain ⟨hv, hY⟩ := tendsto_inf.mp hx
      have hY' := tendsto_comap_iff.mp hY
      exact H.limit x P (tendsto_spacing_zero.comp hv) hY' n
    exact hlim.abs.eventually_lt_const (hn P hP)
  have hx : failures H n L ε =
      Window.missed (fixed (clusterLaws ν S p) (timeAct p)) V L := by
    ext t
    constructor
    · rintro ⟨u, hu, hv⟩ _ _
      exact ⟨u, hu, not_lt.mpr hv⟩
    · intro h
      obtain ⟨u, hu, hv⟩ := h Q hQ
      exact ⟨u, hu, not_lt.mp hv⟩
  rw [hx]
  exact ⟨Window.probe_length hν hS hp hi hu a hV L t₀ hγ,
    fun _ hs => Window.probe_count hν hS hp hi hu a hV L t₀ hs hγ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Uniform
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! Long visits to a fixed law. Window lengths can be prescribed after
passing to a subsequence of the realizing times. A single subsequence
works for every choice of a point inside each window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ η : FieldLaw 2} {a b : ℕ → Spacing} {u : ℕ → Spacing} {r : Spacing}

open Selection.Speed (spacing)

variable {t : ℕ → ℝ} {Δ : ℝ}

/-- Any fixed window around a realization of a scaling law eventually
stays in the specified visit set. On that entire window the logarithm
of the raw probe ratio is close to the linear function of the shift. -/
theorem fixed_window (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : Tendsto t atTop atTop)
    (hY : Tendsto (fun j => law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 μ))
    (hd : Scales μ Δ) {V : Set Spacing}
    (hV : V ∈ atBot ⊓ comap (law ν S (probeUnit ν S p)) (𝓝 μ))
    (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ d : ℝ, |d| ≤ L → spacing (t j + d) ∈ V ∧
      |Real.log (probeNorm ν S p (spacing (t j + d)) / probeNorm ν S p (spacing (t j))) +
        d * Δ| < ε := by
  have ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hμ : μ ∈ clusterLaws ν S p := ⟨_, ha, hY⟩
  by_contra hbad
  obtain ⟨k, hk, hf⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  choose s hs hfail using fun j => show ∃ d : ℝ, |d| ≤ L ∧
      ¬ (spacing (t (k j) + d) ∈ V ∧
        |Real.log (probeNorm ν S p (spacing (t (k j) + d)) / probeNorm ν S p (spacing (t (k j)))) +
          d * Δ| < ε) from by
    simpa only [not_forall, exists_prop] using hf j
  obtain ⟨d, _, l, hl, hlim⟩ := isCompact_Icc.tendsto_subseq (x := s)
    (fun j => abs_le.mp (hs j))
  have hkl := hk.comp hl.tendsto_atTop
  have htime := ht.comp hkl
  obtain ⟨hfield, hratio⟩ := timeAct_limit hν hS hp htime (hY.comp hkl) hlim
  have he : timeAct p d μ = μ := act_eq_of_scales hν hS hp hμ hd _
  rw [he] at hfield
  have ht' : Tendsto (fun i => t (k (l i)) + s (l i)) atTop atTop :=
    tendsto_atTop_mono (fun i => add_le_add le_rfl (abs_le.mp (hs (l i))).1)
      (tendsto_atTop_add_const_right atTop (-L) htime)
  have hv : Vanishing (fun i => spacing (t (k (l i)) + s (l i))) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ht'
  have hv' : Tendsto (fun i => spacing (t (k (l i)) + s (l i))) atTop
      (atBot ⊓ comap (law ν S (probeUnit ν S p)) (𝓝 μ)) :=
    tendsto_inf.mpr ⟨Ratio.tendsto_atBot_of_vanishing hv, tendsto_comap_iff.mpr hfield.1⟩
  have hlog := (hratio.log (gain_pos hp (cluster_unit hν hS hp hμ).1 _).ne').add
    (hlim.mul_const Δ)
  rw [gain_eq_rpow hν hS hp hμ hd, Real.rpow_def_of_pos (spacing d).property, Real.log_exp,
    show Real.log (spacing d).val = -d from Real.log_exp _, neg_mul, neg_add_cancel] at hlog
  obtain ⟨i, hi, hi'⟩ := ((hv'.eventually_mem hV).and
    (hlog.abs.eventually_lt_const (by simpa only [abs_zero] using hε))).exists
  exact hfail (l i) ⟨hi, hi'⟩

/-- Thin a given realization once. Every array of shifts inside the
prescribed windows converges to the same field law with all its mixed
moments. The raw scale ratios are controlled even for diverging shifts. -/
theorem long_visits (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : Tendsto t atTop atTop)
    (hY : Tendsto (fun j => law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 μ))
    (hd : Scales μ Δ) (L ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun j => t (k j) - L j) atTop atTop ∧
      (∀ j, ∀ d : ℝ, |d| ≤ L j →
        |Real.log (probeNorm ν S p (spacing (t (k j) + d)) / probeNorm ν S p (spacing (t (k j)))) +
          d * Δ| < ε j) ∧
      ∀ s : ℕ → ℝ, (∀ᶠ j in atTop, |s j| ≤ L j) →
        HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (spacing (t (k j) + s j))) μ := by
  let l := atBot ⊓ comap (law ν S (probeUnit ν S p)) (𝓝 μ)
  have : l.IsCountablyGenerated := visit_countablyGenerated hν hS hp μ
  obtain ⟨V, hV⟩ := l.exists_antitone_basis
  choose N hN using fun j : ℕ => eventually_atTop.mp
    ((ht.eventually_ge_atTop ((j : ℝ) + L j)).and
      (fixed_window hν hS hp ht hY hd (hV.mem j) (L j) (hε j)))
  let k : ℕ → ℕ := Nat.rec (N 0) fun j m => max (m + 1) (N (j + 1))
  have hk : StrictMono k := strictMono_nat_of_lt_succ fun j =>
    (Nat.lt_succ_self (k j)).trans_le (le_max_left _ _)
  have hkn (j : ℕ) : N j ≤ k j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  have hwin (j : ℕ) := hN j (k j) (hkn j)
  refine ⟨k, hk, tendsto_atTop_mono (fun j => le_sub_iff_add_le.mpr (hwin j).1)
    tendsto_natCast_atTop_atTop, fun j d hd' => ((hwin j).2 d hd').2, ?_⟩
  intro s hs
  have hv : Tendsto (fun j => spacing (t (k j) + s j)) atTop l := by
    intro W hW
    exact mem_map.mpr ((hs.and (hV.eventually_subset hW)).mono fun j hj =>
      hj.2 ((hwin j).2 _ hj.1).1)
  obtain ⟨ha, hμ⟩ := tendsto_inf.mp hv
  have hlim := tendsto_comap_iff.mp hμ
  exact Selection.probe_limit_of_tendsto hν hS hp (tendsto_spacing_zero.comp ha) hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
end

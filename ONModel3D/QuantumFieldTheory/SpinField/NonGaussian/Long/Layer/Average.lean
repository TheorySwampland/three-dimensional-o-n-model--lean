module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Layer.Site

/-! Resample just the first unused wave after the coarse test. The full coarse indicator stays on the right side, together with any nonnegative weight known before this replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
namespace Layer

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I}

open scoped Classical

def flag (p : Layer) (loc : I → Site) (j : ℕ) (ω : Table) (b : Site) (w : List I) : ℝ≥0∞ :=
  (p.event loc j b w).indicator (fun _ => 1) ω

theorem flag_le (p : Layer) (loc : I → Site) (j : ℕ) (ω : Table) (b : Site) (w : List I) :
    p.flag loc j ω b w ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le) _

theorem flag_measurable (p : Layer) (loc : I → Site) (j : ℕ) (b : Site) (w : List I) :
    Measurable fun ω => p.flag loc j ω b w :=
  measurable_const.indicator (p.measurable_event ..)

theorem replace_measurable (p : Layer) (h : ℕ) (ω : Table) :
    Measurable (p.replace h ω) :=
  (measurable_replaceAt (p.index h)).comp (measurable_const.prodMk measurable_id)

theorem flag_integral (p : Layer) (loc : I → Site) (h j : ℕ) (ω : Table) (b : Site) (w : List I) :
    (∫⁻ c, p.flag loc j (p.replace h ω c) b w ∂Normal.law) =
      Normal.law (p.rescreen loc h j ω w b) := by
  have hs : MeasurableSet (p.rescreen loc h j ω w b) :=
    (p.measurable_event loc j b w).preimage (p.replace_measurable h ω)
  rw [← lintegral_indicator_one hs]
  rfl

def charge (p : Layer) (j t : ℕ) :=
  ENNReal.ofReal (p.size j ^ 3) *
    ENNReal.ofReal (angular p.K p.δ * (p.k:ℝ)^2 * (p.size t / p.size j)^2)

theorem charge_ne_top (p : Layer) (j t : ℕ) : p.charge j t ≠ ⊤ := by unfold charge; finiteness

variable {Λ : Finset Site} {T : Finset ↥Λ} {v : List ↥Λ}

theorem Valid.conditional (hp : p.Valid) (ht : t < j) (hj : j ≤ p.k) (hf : p.fine j)
    (ω : Table) (v : List ↥Λ) (hy : ∀ i ∈ T, dist i.val y ≤ 4*p.size t) :
    (∫⁻ c, ∑ i ∈ T, p.flag Subtype.val j (p.replace (t-4) ω c) i.val v ∂Normal.law) ≤
      p.charge j t * p.flag Subtype.val (t-4) ω y v := by
  by_cases he : ω ∈ p.event Subtype.val (t-4) y v
  · rw [show p.flag Subtype.val (t-4) ω y v = 1 from Set.indicator_of_mem he _,mul_one,
      lintegral_finsetSum _ (fun i _ => (p.flag_measurable _ j i.val v).comp
        (p.replace_measurable (t-4) ω))]
    simp_rw [flag_integral]
    exact hp.site_count ht.le (Nat.sub_le _ _) ((Nat.sub_le t 4).trans_lt ht) hj hf ω v hy
  have hz (c : Coeff) (i : ↥Λ) (hi : i ∈ T) :
      p.flag Subtype.val j (p.replace (t-4) ω c) i.val v = 0 := by
    refine Set.indicator_of_notMem (fun h => he ?_) _
    rw [← hp.event_replace (((Nat.sub_le t 4).trans ht.le).trans hj) ω c]
    exact hp.retain hj ht.le h (by rw [dist_comm]; exact hy i hi)
  refine (lintegral_mono (g := fun _ : Coeff => (0:ℝ≥0∞))
    (fun c => (Finset.sum_eq_zero (hz c)).le)).trans ?_
  simp

theorem Valid.average (hp : p.Valid) (ht : t < j) (hj : j ≤ p.k) (hf : p.fine j)
    (v : List ↥Λ) (hy : ∀ i ∈ T, dist i.val y ≤ 4*p.size t)
    {W : Table → ℝ≥0∞} (hw : Measurable W)
    (hu : ∀ ω c, W (p.replace (t-4) ω c) = W ω) :
    (∫⁻ ω, W ω * (∑ i ∈ T, p.flag Subtype.val j ω i.val v) ∂law) ≤
      p.charge j t * ∫⁻ ω, W ω * p.flag Subtype.val (t-4) ω y v ∂law := by
  rw [refresh (p.index (t-4))
    (f := fun ω => W ω * (∑ i ∈ T, p.flag Subtype.val j ω i.val v))
    (hw.mul (Finset.measurable_sum T fun i _ =>
    p.flag_measurable Subtype.val j i.val v)),
    ← lintegral_const_mul' _ _ (p.charge_ne_top j t)]
  refine lintegral_mono fun ω => ?_
  change (∫⁻ c, W (p.replace (t-4) ω c) *
    (∑ i ∈ T, p.flag Subtype.val j (p.replace (t-4) ω c) i.val v) ∂Normal.law) ≤ _
  simp_rw [hu ω]
  have hmc : Measurable (fun c => ∑ i ∈ T,
      p.flag Subtype.val j (p.replace (t-4) ω c) i.val v) :=
    Finset.measurable_sum T fun i _ =>
      (p.flag_measurable Subtype.val j i.val v).comp (p.replace_measurable (t-4) ω)
  rw [lintegral_const_mul _ hmc,mul_left_comm (p.charge j t)]
  exact mul_le_mul_right (hp.conditional ht hj hf ω v hy) _

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end

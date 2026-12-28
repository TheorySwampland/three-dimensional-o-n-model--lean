module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Layer.Entry

/-! Group endpoints by their fine cell. The location map need only
be injective on the selected targets. Each label accounts for at most one full cell volume, including the endpoints at the half-open boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

open NonGaussian Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
namespace Layer

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I}

open scoped Classical
variable {T : Finset I} {v : List I}

def rescreen (p : Layer) (loc : I → Site) (h j : ℕ) (ω : Table) (w : List I) (b : Site) :=
  {c : Coeff | p.replace h ω c ∈ p.event loc j b w}

theorem Valid.support (hp : p.Valid) (hj : j ≤ p.k) (hf : p.fine j)
    (he : (p.rescreen loc h j ω w b).Nonempty) :
    p.near j b ∧ p.arrives loc j w b := by
  obtain ⟨c,hc⟩ := he
  obtain ⟨hn,hw⟩ := hc hf
  exact ⟨hn,(hp.common_of_passes hj hn hw).arrives⟩

theorem Valid.same (hp : p.Valid) (hj : j ≤ p.k) (hf : p.fine j)
    (hb : tile (p.index j) b = tile (p.index j) z) :
    p.rescreen loc h j ω w b ⊆ p.choices loc h j ω w z := by
  intro c hc
  obtain ⟨hn,hw⟩ := hc hf
  exact (common.congr hb).mp (hp.common_of_passes hj hn hw)

theorem Valid.fibre (hp : p.Valid) (hj : j ≤ p.k) (hf : p.fine j)
    (h : ℕ) (ω : Table) (v : List I) (b : Site)
    (hT : Set.InjOn loc (↑T : Set I))
    (he : ∀ x ∈ T, tile (p.index j) (loc x) = tile (p.index j) b) :
    (∑ x ∈ T, Normal.law (p.rescreen loc h j ω v (loc x))) ≤
      ENNReal.ofReal (p.size j ^ 3) * Normal.law (p.choices loc h j ω v b) := by
  refine (Finset.sum_le_sum fun x hx => measure_mono (hp.same (loc := loc)
    (ω := ω) (h := h) (w := v) hj hf (he x hx)) (μ := Normal.law)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_left
  rw [← ENNReal.ofReal_natCast]
  have hc : T.card ≤ (2^(p.index j))^3 := by
    have hs : T.image loc ⊆ Relative.block (Local.corner (p.index j) b) (p.index j) := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
      exact Local.mem_block.mpr (he u hu)
    rw [← Finset.card_image_of_injOn hT,← Encounter.cube_card (Local.corner (p.index j) b)]
    exact Finset.card_le_card hs
  exact ENNReal.ofReal_le_ofReal (by unfold size; exact_mod_cast hc)

theorem Valid.site_count (hp : p.Valid) (ht : t ≤ j) (hh : h ≤ t) (hh' : h < j)
    (hj : j ≤ p.k) (hf : p.fine j) (ω : Table) (v : List I)
    (hT : Set.InjOn loc (↑T : Set I))
    (hy : ∀ i ∈ T, dist (loc i) y ≤ 4*p.size t) :
    ∑ i ∈ T, Normal.law (p.rescreen loc h j ω v (loc i)) ≤
      ENNReal.ofReal (p.size j ^ 3) *
        ENNReal.ofReal (angular p.K p.δ * (p.k:ℝ)^2 * (p.size t / p.size j)^2) := by
  let f := fun i : I => tile (p.index j) (loc i)
  let A := fun i : I => p.rescreen loc h j ω v (loc i)
  let U := T.filter fun i => (A i).Nonempty
  have hsub : U ⊆ T := Finset.filter_subset _ _
  have ha (i) (hi : i ∈ U) := hp.support hj hf
    (loc := loc) (w := v) (b := (loc i)) (h := h) (ω := ω) (Finset.mem_filter.mp hi).2
  have hs : Set.SurjOn f (U : Set I) (↑(U.image f) : Set Site) := fun _ hd =>
    Finset.mem_image.mp hd
  obtain ⟨P,hu,hi,he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hs
  have hcount := hp.count (loc := loc) (w := v) ht hh hh' hj hf
    (fun i hx => (ha i (hu hx)).1) (fun i hx => (ha i (hu hx)).2)
    (fun i hx => hy i (hsub (hu hx))) hi ω
  change (∑ i ∈ T, Normal.law (A i)) ≤ _
  rw [← Finset.sum_subset hsub (by
    intro i ht hn
    have hz : A i = ∅ := Set.not_nonempty_iff_eq_empty.mp fun h => hn (Finset.mem_filter.mpr ⟨ht,h⟩)
    rw [hz,measure_empty])]
  refine le_trans ?_ (mul_le_mul_right hcount _)
  have hsum : (∑ d ∈ P.image f,
      ∑ x ∈ U.filter (fun i => f i = d), Normal.law (A x)) =
        ∑ x ∈ U, Normal.law (A x) := by
    rw [he]
    exact Finset.sum_fiberwise_of_maps_to (fun i h => Finset.mem_image.mpr ⟨i,h,rfl⟩) _
  rw [← hsum,Finset.sum_image hi,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hp.fibre hj hf h ω v (loc i)
    (fun _ hx _ hy => hT (hsub (Finset.mem_filter.mp hx).1) (hsub (Finset.mem_filter.mp hy).1)) fun _ hx =>
    (Finset.mem_filter.mp hx).2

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

theorem Valid.conditional (hp : p.Valid) (ht : t < j) (hj : j ≤ p.k) (hf : p.fine j)
    (ω : Table) (v : List I) (hT : Set.InjOn loc (↑T : Set I))
    (hy : ∀ i ∈ T, dist (loc i) y ≤ 4*p.size t) :
    (∫⁻ c, ∑ i ∈ T, p.flag loc j (p.replace (t-4) ω c) (loc i) v ∂Normal.law) ≤
      p.charge j t * p.flag loc (t-4) ω y v := by
  by_cases he : ω ∈ p.event loc (t-4) y v
  · rw [show p.flag loc (t-4) ω y v = 1 from Set.indicator_of_mem he _,mul_one,
      lintegral_finsetSum T (f := fun i c => p.flag loc j (p.replace (t-4) ω c) (loc i) v) (fun i _ => (p.flag_measurable loc j (loc i) v).comp
        (p.replace_measurable (t-4) ω))]
    simp_rw [flag_integral]
    exact hp.site_count ht.le (Nat.sub_le _ _) ((Nat.sub_le t 4).trans_lt ht) hj hf ω v hT hy
  have hz (c : Coeff) (i : I) (hi : i ∈ T) :
      p.flag loc j (p.replace (t-4) ω c) (loc i) v = 0 := by
    refine Set.indicator_of_notMem (fun h => he ?_) _
    rw [← hp.event_replace (((Nat.sub_le t 4).trans ht.le).trans hj) ω c]
    exact hp.retain hj ht.le h (by rw [dist_comm]; exact hy i hi)
  refine (lintegral_mono (g := fun _ : Coeff => (0:ℝ≥0∞))
    (fun c => (Finset.sum_eq_zero (hz c)).le)).trans ?_
  simp

theorem Valid.average (hp : p.Valid) (ht : t < j) (hj : j ≤ p.k) (hf : p.fine j)
    (v : List I) (hT : Set.InjOn loc (↑T : Set I))
    (hy : ∀ i ∈ T, dist (loc i) y ≤ 4*p.size t)
    {W : Table → ℝ≥0∞} (hw : Measurable W)
    (hu : ∀ ω c, W (p.replace (t-4) ω c) = W ω) :
    (∫⁻ ω, W ω * (∑ i ∈ T, p.flag loc j ω (loc i) v) ∂law) ≤
      p.charge j t * ∫⁻ ω, W ω * p.flag loc (t-4) ω y v ∂law := by
  rw [refresh (p.index (t-4))
    (f := fun ω => W ω * (∑ i ∈ T, p.flag loc j ω (loc i) v))
    (hw.mul (Finset.measurable_sum T fun i _ =>
    p.flag_measurable loc j (loc i) v)),
    ← lintegral_const_mul' _ _ (p.charge_ne_top j t)]
  refine lintegral_mono fun ω => ?_
  change (∫⁻ c, W (p.replace (t-4) ω c) *
    (∑ i ∈ T, p.flag loc j (p.replace (t-4) ω c) (loc i) v) ∂Normal.law) ≤ _
  simp_rw [hu ω]
  have hmc : Measurable (fun c => ∑ i ∈ T,
      p.flag loc j (p.replace (t-4) ω c) (loc i) v) :=
    Finset.measurable_sum T fun i _ =>
      (p.flag_measurable loc j (loc i) v).comp (p.replace_measurable (t-4) ω)
  rw [lintegral_const_mul _ hmc,mul_left_comm (p.charge j t)]
  exact mul_le_mul_right (hp.conditional ht hj hf ω v hT hy) _

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
end

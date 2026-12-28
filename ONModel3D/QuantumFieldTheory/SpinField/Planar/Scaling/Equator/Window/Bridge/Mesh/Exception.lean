module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Clock

/-! An ordinary word may miss the pins and meet too few cells only
if the transit was short, a forbidden set held too much time, or one
cell held too much time. All three charges use the same bridge law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh

open MeasureTheory Finset
open NonGaussian.Bridge NonGaussian.Bridge.Occupation
open NonGaussian.Relative (Clock clock)
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {U V J : Finset Site} {A B L : ℝ}

theorem upper_tail (F : Clock Ω) (μ : Measure Ω) [IsFiniteMeasure μ] (D : Finset Site)
    (n : ℕ) (ha : 0 < A) : μ.real {h | A < F.spent D h} ≤ F.power μ D n / A^n := by
  rw [le_div_iff₀' (pow_pos ha n)]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (pow_nonneg ha.le n)).trans
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun h => pow_nonneg (F.nonneg D h) n)
      (F.integrable_power μ D n) _)
  exact fun h hh => pow_le_pow_left₀ ha.le (le_of_lt hh) n

theorem cells_tail (F : Clock Ω) (μ : Measure Ω) [IsFiniteMeasure μ] (V : Finset Site)
    (cell : Site → Site) (n : ℕ) (hb : 0 < B) :
    μ.real (⋃ z ∈ V.image cell, {h | B < F.spent (tile V cell z) h}) ≤
      ∑ z ∈ V.image cell, F.power μ (tile V cell z) n / B^n :=
  (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun _ _ => upper_tail F μ _ n hb)

variable {Λ : Finset Site} {f : Site → ↥Λ}

def avoids (J : Finset Site) (s : Finset ↥Λ) : Prop := ∀ i ∈ s, i.val ∉ J

def short (J U : Finset Site) (f : Site → ↥Λ) (A : ℝ) : Set (History ↥Λ) :=
  {h | avoids J (visited (h 0)) ∧ (clock f).spent U h < A}

def few (J V : Finset Site) (cell : Site → Site) (L : ℝ) : Set (Finset ↥Λ) :=
  {s | avoids J s ∧ ((cells V cell s).card : ℝ) < L}

theorem small_cover (cell : Site → Site) (hv : V ⊆ U) (hf : ∀ z ∈ V, (f z).val = z)
    (hp : 0 < B) (hl : L * (2*B) ≤ A) :
    {h : History ↥Λ | visited (h 0) ∈ few J V cell L} ⊆
      short J U f A ∪ {h | A/2 < (clock f).spent (U \ V) h} ∪
        ⋃ z ∈ V.image cell, {h | B < (clock f).spent (tile V cell z) h} := by
  rintro h ⟨hj,hc⟩
  by_cases hu : (clock f).spent U h < A
  · exact .inl (.inl ⟨hj,hu⟩)
  by_cases he : A/2 < (clock f).spent (U \ V) h
  · exact .inl (.inr he)
  right
  by_contra hn
  refine hc.not_ge (visited_count cell h hv hf (le_of_not_gt hu) (le_of_not_gt he) ?_ hp hl)
  intro z hz
  exact le_of_not_gt fun ht => hn (Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨hz,ht⟩⟩)

theorem few_bound (μ : Measure (History ↥Λ)) [IsFiniteMeasure μ] (cell : Site → Site)
    (n m : ℕ) (hv : V ⊆ U) (hf : ∀ z ∈ V, (f z).val = z)
    (ha : 0 < A) (hb : 0 < B) (hl : L * (2*B) ≤ A) :
    μ.real {h | visited (h 0) ∈ few J V cell L} ≤
      μ.real (short J U f A) + (clock f).power μ (U \ V) n / (A/2)^n +
        ∑ z ∈ V.image cell, (clock f).power μ (tile V cell z) m / B^m := by
  refine (measureReal_mono (small_cover cell hv hf hb hl)).trans
    ((measureReal_union_le _ _).trans (add_le_add ?_ (cells_tail _ _ _ _ m hb)))
  exact (measureReal_union_le _ _).trans
    (add_le_add le_rfl (upper_tail _ _ _ n (half_pos ha)))

/-- The exceptional set is a set of spatial words, so the random choice
of cells can be made independently of all holding times. -/
theorem exception {E : Type} [Fintype E] (g : NonGaussian.Bridge.Graph ↥Λ E) (x y : ↥Λ)
    (cell : Site → Site) (n m : ℕ)
    (hv : V ⊆ U) (hf : ∀ z ∈ V, (f z).val = z)
    (ha : 0 < A) (hb : 0 < B) (hl : L * (2*B) ≤ A) {δ G : ℝ}
    (hs : let μ := law g x y
          μ.real (short J U f A) + (clock f).power μ (U \ V) n / (A/2)^n +
            (∑ z ∈ V.image cell, (clock f).power μ (tile V cell z) m / B^m) ≤ δ * G)
    (hδ : 0 ≤ δ) :
    ∃ S : Set (List ↥Λ),
      (∑' w, S.indicator (ordinary g 1 x y) w) ≤ ENNReal.ofReal δ * ENNReal.ofReal G ∧
      ∀ w ∉ S, (∀ i ∈ w, i.val ∉ J) →
        L ≤ ((w.toFinset.filter fun i => i.val ∈ V).image fun i => cell i.val).card := by
  refine ⟨{w : List ↥Λ | w.toFinset ∈ few J V cell L},?_,?_⟩
  · rw [law_support,← ENNReal.ofReal_mul hδ]
    have hu := (few_bound (law g x y) cell n m hv hf ha hb hl).trans hs
    exact (ofReal_measureReal (μ := law g x y)).ge.trans (ENNReal.ofReal_le_ofReal hu)
  intro w hw hj
  exact le_of_not_gt fun hn => hw ⟨fun i hi => hj _ (List.mem_toFinset.mp hi),hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh
end

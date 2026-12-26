module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Persist.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Simple

/-! Visibility persists for one common interval of positive source
increments. On the product with the unrestricted index of the marked
window, both response rows have the same limit along every refining
ultrafilter. This gives a uniform estimate over the original sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Critical Collision Pencil Filter QFTInfra.Foundation
open scoped Topology

variable {μ : FieldLaw 2} {Δ : ℝ} {A B : Source} {x : Point 2}

private theorem response_track {ι : Type} {L : Filter ι} [L.NeBot] {t : ι → ℝ}
    {f : ι → RealTest} {c : Data} {C : ℝ}
    (hm : RegularLaw μ) (ha : Valid A) (hb : Valid B) (hp : 0 < first μ A)
    (hf : ∀ i, Window (f i)) (hC : 0 ≤ C) (hbound : ∀ i, Bound (coeff μ (A+B) (f i)) C)
    (hmark : Tracks L μ A f c) (ht : Tendsto t L (𝓝[>] 0)) :
    Tendsto (fun i =>
      response μ (A + t i • B) (f i) (position μ (A + t i • B)) -
      response μ A (f i) (position μ A)) L (𝓝 0) := by
  obtain ⟨hmove,hbase,hcont⟩ := segment_rows hm ha hb hf hC hbound hmark ht 1
  have hz := (position_tendsto (B := fun r : ℝ => A + r • B)
    (first_add_tendsto hm ha hb) hp).comp ht
  have h₁ := hmove.tendsto_comp hcont.continuousAt hz
  have h₀ := hbase.tendsto_comp (hcont.continuousAt (x := position μ A)) tendsto_const_nhds
  have hs := h₁.sub h₀
  rw [sub_self] at hs
  exact hs

theorem response_add_tendsto (hm : RegularLaw μ) (hu : UnitCovariance μ Δ)
    (hd : 0 < Δ) (hd' : Δ < 3/2) (ha : Valid A) (hb : Valid B)
    (hp : 0 < first μ A) {f : ℕ → RealTest} (hf : Concentrates f x) :
    Tendsto (fun p : ℝ × ℕ =>
      response μ (A + p.1 • B) (f p.2) (position μ (A + p.1 • B)) -
      response μ A (f p.2) (position μ A)) (𝓝[>] 0 ×ˢ ⊤) (𝓝 0) := by
  obtain ⟨M,hM,hprice⟩ := price_bound hu hd hd' (ha.add hb 1)
  let C := max (price μ ((A+B) 0) ((A+B) 1)) M
  have hC : 0 ≤ C := hM.le.trans (le_max_right _ _)
  have hbound (p : ℝ × ℕ) : Bound (coeff μ (A+B) (f p.2)) C := by
    refine coeff_bound hm (ha.add hb) (hf.window _) (le_max_left _ _) ?_
    refine le_trans ?_ (le_max_right _ _)
    simpa only [(hf.1 p.2).2.2,mul_one] using hprice _ (hf.window p.2)
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have ht : Tendsto Prod.fst (U : Filter (ℝ × ℕ)) (𝓝[>] (0:ℝ)) := tendsto_fst.mono_left hU
  obtain ⟨c,hc⟩ := track_point (U.map Prod.snd) hm hu hd hd' ha hf
  have hmark : Tracks (U : Filter (ℝ × ℕ)) μ A (fun p => f p.2) c := by
    intro j k
    have hj := hc j k
    rw [Ultrafilter.coe_map] at hj
    exact tendsto_map'_iff.mp hj
  exact response_track (f := fun p : ℝ × ℕ => f p.2) hm ha hb hp
    (fun p => hf.window p.2) hC hbound hmark ht

private theorem uniform_lower {F : ℝ → ℕ → ℂ} {G : ℕ → ℂ} {c : ℝ}
    (hl : Tendsto (fun p : ℝ × ℕ => F p.1 p.2 - G p.2) (𝓝[>] 0 ×ˢ ⊤) (𝓝 0))
    (hc : 0 < c) (hresp : ∀ n, c ≤ ‖G n‖) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n, c/2 ≤ ‖F t n‖ := by
  obtain ⟨s,hs,T,hT,hst⟩ := mem_prod_iff.mp (Metric.tendsto_nhds.mp hl _ (half_pos hc))
  rw [mem_top.mp hT] at hst
  filter_upwards [hs] with t ht n
  have he : dist (F t n - G n) 0 < c/2 :=
    hst (show (t,n) ∈ s ×ˢ Set.univ from ⟨ht,Set.mem_univ _⟩)
  rw [dist_zero_right, norm_sub_rev] at he
  linarith only [hresp n, he, norm_sub_norm_le (G n) (F t n)]

theorem visible_add (hm : RegularLaw μ) (hu : UnitCovariance μ Δ) (hd : 0 < Δ)
    (hd' : Δ < 3/2) (ha : Valid A) (hb : Valid B) (hp : 0 < first μ A)
    (hv : Visible μ A x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < first μ (A + t • B) ∧ Visible μ (A + t • B) x := by
  obtain ⟨f,c,hf,hc,hresp⟩ := hv
  have hl := response_add_tendsto hm hu hd hd' ha hb hp hf
  have hs := uniform_lower
    (F := fun t n => response μ (A + t • B) (f n) (position μ (A + t • B)))
    (G := fun n => response μ A (f n) (position μ A)) hl hc hresp
  filter_upwards [hs, (first_add_tendsto hm ha hb).eventually_const_lt hp] with t ht hp'
  exact ⟨hp', f, c/2, hf, half_pos hc, ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

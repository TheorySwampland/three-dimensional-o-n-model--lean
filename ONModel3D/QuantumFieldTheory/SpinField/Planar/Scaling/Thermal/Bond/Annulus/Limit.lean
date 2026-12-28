module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus.Approximation

/-! Recover a signed continuum sphere directly from the annular
tests. The same lattice compares any two sufficiently fine tests,
even when their approximation indices are very different. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {A : Annulus} {J : ℝ → ℝ} {u : ℕ → ℕ} {hup : ∀ i, 0 < u i}
    {a ε : ℝ} {y : ℕ → Vector ν} {w : Magnetic Q}

def sphere (A : Annulus) (Q : FieldLaw 2) (a : ℝ) : Magnetic Q :=
  limUnder atTop (fun m => probe Q (A.outer a m))

variable (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) (hp : Profile A Q J) (hb : Aligned A Q a) (ha : 0 < a)
    (hy : Strong hS f hup y w)
    (hn : ∀ i, 0 ≤ ⟪near ν a (u i),y i⟫_ℝ)
    (hw : ∃ d > (0 : ℝ), ∀ᶠ m in atTop, d < ⟪probe Q (A.outer a m),w⟫_ℝ)

include hν hu hc ha hy hn hw

include hb in
theorem Transfer.oriented_at (h : Transfer A ν hS f hup) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      ‖near ν a (u i) - read ν hS f (reciprocal (u i) (hup i)) (A.outer a m)‖ < ε := by
  obtain ⟨d,hd,hw⟩ := hw
  have hpos : 0 < ‖w‖ + 1 := by positivity
  let δ := min ε (d / (‖w‖ + 1))
  have hδ : 0 < δ := lt_min he (div_pos hd hpos)
  filter_upwards [hw,h.approximate_at hν hu hc hb ha hδ] with m hm hclose
  have ht := (strong_read hS f hup ν Q (A.outer a m)).inner hc hy
  filter_upwards [hclose,ht.eventually_const_lt hm,(hy.norm hc).eventually_lt_const (lt_add_one _)]
    with i hi hi' hb
  obtain ⟨c,hs,he⟩ := hi
  let X := near ν a (u i)
  let F := read ν hS f (reciprocal (u i) (hup i)) (A.outer a m)
  have ht : ⟪F - c • X,y i⟫_ℝ < d := by
    refine (real_inner_le_norm _ _).trans_lt ?_
    rw [norm_sub_rev]
    have hx : ‖c • X - F‖ < d / (‖w‖ + 1) := he.trans_le (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left hb.le (norm_nonneg _)).trans_lt
      ((lt_div_iff₀ hpos).mp hx)
  rw [inner_sub_left,real_inner_smul_left] at ht
  have hpos' : 0 < c * ⟪X,y i⟫_ℝ := by
    change d < ⟪F,y i⟫_ℝ at hi'
    linarith only [hi',ht]
  have h₁ := (abs_of_pos (pos_of_mul_pos_left hpos' (hn i))).symm.trans hs
  rw [h₁,one_smul] at he
  exact he.trans_le (min_le_left _ _)

include hb in
theorem Transfer.strong_of_pair_at (h : Transfer A ν hS f hup) :
    Tendsto (fun m => probe Q (A.outer a m)) atTop (𝓝 (A.sphere Q a)) ∧
      Strong hS f hup (fun i => near ν a (u i)) (A.sphere Q a) := by
  have hh := fun {δ : ℝ} (hδ : 0 < δ) => h.oriented_at hν hu hc hb ha hy hn hw hδ
  have hcy : CauchySeq (fun m => probe Q (A.outer a m)) := by
    refine Metric.cauchySeq_iff.mpr fun δ hδ => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hh (by positivity : 0 < δ/4))
    refine ⟨N,fun m hm n hn => ?_⟩
    have ht := ((strong_read hS f hup ν Q (A.outer a m)).sub
      (strong_read hS f hup ν Q (A.outer a n))).norm hc
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (le_of_tendsto ht ?_) (half_lt_self hδ)
    filter_upwards [hN m hm,hN n hn] with i hi hj
    rw [← dist_eq_norm] at hi hj ⊢
    exact (dist_triangle_left _ _ _).trans ((add_lt_add hi hj).le.trans_eq (by ring))
  have hl : Tendsto (fun m => probe Q (A.outer a m)) atTop (𝓝 (A.sphere Q a)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcy)
  refine ⟨hl,fun δ hδ => ?_⟩
  obtain ⟨m,hm,hj⟩ := ((hh hδ).and (Metric.tendsto_nhds.mp hl _ hδ)).exists
  exact ⟨A.outer a m,by rwa [← dist_eq_norm,dist_comm],hm⟩

include hp in
theorem Transfer.oriented (h : Transfer A ν hS f hup) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      ‖near ν a (u i) - read ν hS f (reciprocal (u i) (hup i)) (A.outer a m)‖ < ε :=
  h.oriented_at hν hu hc (hp.aligned ha) ha hy hn hw he

include hp in
theorem Transfer.strong_of_pair (h : Transfer A ν hS f hup) :
    Tendsto (fun m => probe Q (A.outer a m)) atTop (𝓝 (A.sphere Q a)) ∧
      Strong hS f hup (fun i => near ν a (u i)) (A.sphere Q a) :=
  h.strong_of_pair_at hν hu hc (hp.aligned ha) ha hy hn hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus
end

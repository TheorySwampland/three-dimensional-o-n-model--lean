module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus.Limit

/-! One dipole fixes the first sign. Positive nested correlations
then fix the signs at every radius. The resulting line is defined
in terms of the limiting magnetic law and the annular tests alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {A : Annulus} {J : ℝ → ℝ} {u : ℕ → ℕ} {hup : ∀ i, 0 < u i}
    {a b : ℝ} {μ : Crossing.Spectrum}

def Converges (A : Annulus) (Q : FieldLaw 2) : Prop :=
  ∀ {a : ℝ}, 0 < a → Tendsto (fun m => probe Q (A.outer a m)) atTop (𝓝 (A.sphere Q a))

private theorem positive_of_unit (hp : Profile A Q J)
    (hl : Tendsto (fun m => probe Q (A.outer 1 m)) atTop (𝓝 (A.sphere Q 1))) (ha : 0 < a) :
    ∃ d > (0 : ℝ), ∀ᶠ m in atTop, d < ⟪probe Q (A.outer a m), A.sphere Q 1⟫_ℝ := by
  have hpos := hp.positive _ (div_pos zero_lt_one ha)
  have ht := hp.nested a 1 ha zero_lt_one
  have hm := (hp.norm ha).mul (hl.sub_const (A.sphere Q 1)).norm
  rw [sub_self,norm_zero,mul_zero] at hm
  have hh := ht.sub hm
  rw [sub_zero] at hh
  refine ⟨_,half_pos hpos,?_⟩
  filter_upwards [hh.eventually_const_lt (half_lt_self hpos)] with m hx
  have hb := real_inner_le_norm (probe Q (A.outer a m))
    (probe Q (A.outer 1 m) - A.sphere Q 1)
  rw [inner_sub_right] at hb

  linarith only [hx,hb]

theorem Transfer.converges (h : Transfer A ν hS f hup) (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q)
    (hp : Profile A Q J) (hs : A.Positive (integrableWords_of_limit hc)) :
    A.Converges Q ∧ ∀ a : ℝ, 0 < a →
      Strong hS f hup (fun i => near ν a (u i)) (A.sphere Q a) := by
  obtain ⟨H,hH,ho,hc'⟩ := hs
  obtain ⟨hl,hy⟩ := h.strong_of_pair hν hu hc.1 hp zero_lt_one (strong_pair hS H hc)
    (fun i => near_pair_nonneg hν hS f (hup i) hH ho) hc'
  have hn (a : ℝ) (i : ℕ) : 0 ≤ ⟪near ν a (u i),near ν 1 (u i)⟫_ℝ := by
    unfold near
    rcases le_total (width a (u i)) (width 1 (u i)) with ha|ha
    · rw [direction_nested hν ha]
      exact div_nonneg (D_pos hν _).le (D_pos hν _).le
    · rw [real_inner_comm,direction_nested hν ha]
      exact div_nonneg (D_pos hν _).le (D_pos hν _).le
  have ht (a : ℝ) (ha : 0 < a) :=
    h.strong_of_pair hν hu hc.1 hp ha hy (hn a) (positive_of_unit hp hl ha)
  exact ⟨fun {_} ha => (ht _ ha).1,fun _ ha => (ht _ ha).2⟩

theorem Profile.product (hp : Profile A Q J) (hl : A.Converges Q) (ha : 0 < a) (hb : 0 < b) :
    ⟪A.sphere Q a,A.sphere Q b⟫_ℝ = J (b/a) :=
  tendsto_nhds_unique ((hl ha).inner (hl hb)) (hp.nested a b ha hb)

def Profile.line (hp : Profile A Q J) (hl : A.Converges Q) : Line Q where
  sphere := A.sphere Q
  unit := fun {_} ha => tendsto_nhds_unique (hl ha).norm (hp.norm ha)
  positive := by
    intro b hb
    rw [hp.product hl zero_lt_one (zero_lt_one.trans_le hb),div_one]
    exact hp.positive _ (zero_lt_one.trans_le hb)
  homogeneous := by
    intro a b t ha hb ht
    rw [hp.product hl (mul_pos ha ht) (mul_pos hb ht),hp.product hl ha hb,
      mul_div_mul_right _ _ ht.ne']
  calibrated := by
    intro hQ
    have ht := (hl zero_lt_one).inner (𝕜 := ℝ) (((motion hQ).continuous.tendsto _).comp (hl zero_lt_one))
    simp only [Function.comp_def,motion_probe] at ht
    rw [hp.product hl zero_lt_one (by norm_num : (0:ℝ) < 4),div_one]
    exact tendsto_nhds_unique ht hp.reflection

theorem Profile.spectral (hp : Profile A Q J) (hl : A.Converges Q) (hm : Measures J μ) :
    (hp.line hl).Dominates μ ∧ (hp.line hl).Visible μ := by
  obtain ⟨c,C,hc,ht⟩ := hm
  refine ⟨⟨C,?_⟩,⟨c,hc,?_⟩⟩ <;>
    filter_upwards [ht,self_mem_nhdsWithin] with r hr hr' <;>
    simp only [line,hp.product hl zero_lt_one (inv_pos.mpr hr'),div_one]
  · exact hr.2
  exact hr.1

theorem Positive.anchor {hQ : Collision.HasProducts Q} (hs : A.Positive hQ)
    (hp : Profile A Q J) (hl : A.Converges Q) : (hp.line hl).Anchor hQ := by
  obtain ⟨H,hH,ho,c,hc,hw⟩ := hs
  refine ⟨H,hH,ho,hc.trans_le ?_⟩
  exact ge_of_tendsto ((hl zero_lt_one).inner (tendsto_const_nhds (x := dipole H hQ)))
    (hw.mono fun _ hh => hh.le)

theorem Transfer.estimate (h : Transfer A ν hS f hup) (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop) (hp : Profile A Q J) (hl : A.Converges Q) :
    Estimate ν hS f hup (hp.line hl) := by
  intro a ha ε hε
  obtain ⟨m,⟨b,B,hb,hba,hbε,hW,hF,he,hg⟩,hm⟩ :=
    ((h.prepare hν hu hp ha hε).and (Metric.tendsto_nhds.mp (hl ha) _ hε)).exists
  refine ⟨b,_,_,B,hb,hba,hbε,hW,hF,?_,he,hg⟩
  rw [← dist_eq_norm,dist_comm]
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus
end

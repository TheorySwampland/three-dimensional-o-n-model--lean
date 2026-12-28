module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Law

/-! # Refreshing a finite set of white reports in a magnetic experiment

The magnetic likelihood is unchanged by resampling the Gaussian noises
of a finite panel while keeping the spins and all magnetic answers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher

open MeasureTheory Finset
open Budget.Trial
open scoped ENNReal

abbrev Noise := White.Tag → Channel.Vector

def renew (D : Finset White.Tag) (p : Noise × Noise) (j : White.Tag) :=
  if j ∈ D then p.2 j else p.1 j

theorem renew_preserving (D : Finset White.Tag) :
    MeasurePreserving (renew D) (White.noise.prod White.noise) White.noise := by
  have hm : Measurable (renew D) := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j ∈ D
    · simp only [renew, ite_eq_left hj]
      exact (measurable_pi_apply j).comp measurable_snd
    · simp only [renew, ite_eq_right hj]
      exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hm, ?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  have he : renew D ⁻¹' Set.pi (s : Set White.Tag) t =
      Set.pi (↑(s \ D) : Set White.Tag) t ×ˢ Set.pi (↑(s ∩ D) : Set White.Tag) t := by
    ext p
    rw [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_pi, Set.mem_pi]
    constructor
    · intro h
      constructor
      · intro j hj
        obtain ⟨hs, hd⟩ := mem_sdiff.mp hj
        simpa only [renew, ite_eq_right hd] using h j hs
      · intro j hj
        obtain ⟨hs, hd⟩ := mem_inter.mp hj
        simpa only [renew, ite_eq_left hd] using h j hs
    · rintro ⟨h, h'⟩ j hj
      by_cases hd : j ∈ D
      · simp only [renew, ite_eq_left hd]
        exact h' j (mem_inter.mpr ⟨hj, hd⟩)
      · simp only [renew, ite_eq_right hd]
        exact h j (mem_sdiff.mpr ⟨hj, hd⟩)
  have hs : Disjoint (s \ D) (s ∩ D) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').2
  rw [Measure.map_apply hm (.pi s.countable_toSet fun j _ => ht j), he,
    Measure.prod_prod, Measure.infinitePi_pi _ (fun j _ => ht j),
    Measure.infinitePi_pi _ (fun j _ => ht j), ← prod_union hs, sdiff_union_inter]

def refresh (X : ℝ) (D : Finset White.Tag) (p : White.Sample × Noise) : White.Sample :=
  (p.1.1, renew D (p.1.2, fun j => White.signal X j p.1.1 + p.2 j))

theorem refresh_preserving (ν : Channel.State) (X : ℝ) (D : Finset White.Tag) :
    MeasurePreserving (refresh X D) ((White.law ν X).prod White.noise) (White.law ν X) := by
  have hm : Measurable (refresh X D) :=
    measurable_fst.fst.prodMk ((renew_preserving D).measurable.comp
      (measurable_fst.snd.prodMk (Measurable.of_eval fun j =>
        (((White.continuous_signal X j).measurable.comp measurable_fst.fst).add
          ((measurable_pi_apply j).comp measurable_snd)))))
  have hr := (White.preserving ν X).prod (MeasurePreserving.id White.noise)
  have hu := (White.preserving ν X).comp
    (((MeasurePreserving.id ν.toMeasure).prod (renew_preserving D)).comp
      (measurePreserving_prodAssoc ν.toMeasure White.noise White.noise))
  refine ⟨hm, ?_⟩
  have he : refresh X D ∘ Prod.map (White.record X) id =
      White.record X ∘ (Prod.map id (renew D) ∘
        MeasurableEquiv.prodAssoc) := by
    refine funext fun p => Prod.ext rfl (funext fun j => ?_)
    by_cases hj : j ∈ D <;> simp [refresh, renew, White.record, hj] <;> rfl
  rw [← hr.map_eq, Measure.map_map hm hr.measurable, he]
  exact hu.map_eq

def append (X : ℝ) (D : Finset White.Tag) (q : Magnetic.Sample × Noise) : Magnetic.Sample :=
  (refresh X D (q.1.1, q.2), q.1.2)

theorem append_preserving (ν : Channel.State) (X : ℝ) (A : Finset Magnetic.Tag)
    (D : Finset White.Tag) :
    MeasurePreserving (append X D) ((Magnetic.law ν X A).prod White.noise)
      (Magnetic.law ν X A) := by
  have hr : MeasurePreserving (append X D)
      (((White.law ν X).prod Magnetic.bits).prod White.noise)
      ((White.law ν X).prod Magnetic.bits) :=
    ((refresh_preserving ν X D).prod (MeasurePreserving.id Magnetic.bits)).comp
      (((measurePreserving_prodAssoc (White.law ν X) White.noise Magnetic.bits).symm _).comp
        (((MeasurePreserving.id (White.law ν X)).prod Measure.measurePreserving_swap).comp
          (measurePreserving_prodAssoc (White.law ν X) Magnetic.bits White.noise)))
  refine ⟨hr.measurable, ?_⟩
  ext s hs
  let f := s.indicator (1 : Magnetic.Sample → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hs
  have hg : Measurable (fun p => ENNReal.ofReal (Magnetic.factor A p) * f p) :=
    (Magnetic.measurable_factor A).ennreal_ofReal.mul hf
  have hk : Measurable fun q => f (append X D q) := hf.comp hr.measurable
  have hk' : Measurable fun q => ENNReal.ofReal (Magnetic.factor A (append X D q)) *
      f (append X D q) := hg.comp hr.measurable
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, lintegral_map hf hr.measurable,
    lintegral_prod _ hk.aemeasurable,
    Magnetic.lintegral_law ν X A hk.lintegral_prod_right,
    Magnetic.lintegral_law ν X A hf, ← hr.lintegral_comp hg,
    lintegral_prod _ hk'.aemeasurable]
  refine lintegral_congr fun p => ?_
  have hm : Measurable fun w => f (append X D (p,w)) := hk.comp measurable_prodMk_left
  rw [← lintegral_const_mul _ hm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher
end

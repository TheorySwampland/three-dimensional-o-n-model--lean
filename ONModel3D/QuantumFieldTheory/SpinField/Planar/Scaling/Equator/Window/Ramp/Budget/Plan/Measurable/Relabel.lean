module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Reduction

/-!
# Reading a moving label at a fixed coordinate

The precision of a white reading is a part of its label. The reference noise
is independent over all labels and has one law, so it does not change when the
labels at each site are permuted. A function that reads one label at each site
has the same mean when the noise is read at the label of precision zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Budget.Trial Budget.Trial.Magnetic
open scoped ENNReal

/-- A permutation of the index set preserves a product of equal laws. -/
theorem permute_preserving {I E : Type} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (e : Equiv.Perm I) :
    MeasurePreserving (fun x : I → E => fun i => x (e i))
      (Measure.infinitePi fun _ : I => μ) (Measure.infinitePi fun _ : I => μ) := by
  have hm : Measurable fun x : I → E => fun i => x (e i) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  refine ⟨hm,Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have he : (fun x : I → E => fun i => x (e i)) ⁻¹' Set.pi (s : Set I) t =
      Set.pi ((s.map e.toEmbedding : Finset I) : Set I) fun i => t (e.symm i) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_pi,mem_coe,mem_map_equiv]
    constructor
    · intro h i hi
      simpa only [Equiv.apply_symm_apply] using h (e.symm i) hi
    · intro h i hi
      simpa only [Equiv.symm_apply_apply] using h (e i) (by simpa only [Equiv.symm_apply_apply] using hi)
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i),he,
    Measure.infinitePi_pi _ fun i _ => ht (e.symm i),prod_map]
  simp

/-- Exchange the label zero with the label v z at each site z of W. -/
def exchange (W : Finset Site) (v : Site → ℝ) : Equiv.Perm White.Tag where
  toFun j := (j.1,(if j.1 ∈ W then Equiv.swap 0 (v j.1) else Equiv.refl ℝ) j.2)
  invFun j := (j.1,(if j.1 ∈ W then Equiv.swap 0 (v j.1) else Equiv.refl ℝ) j.2)
  left_inv j := by by_cases h : j.1 ∈ W <;> simp [h]
  right_inv j := by by_cases h : j.1 ∈ W <;> simp [h]

def relabel (W : Finset Site) (v : Site → ℝ) (p : Magnetic.Sample) : Magnetic.Sample :=
  ((p.1.1,fun j => p.1.2 (exchange W v j)),p.2)

/-- At the sites of W read the noise of every label at precision zero. -/
def still (W : Finset Site) (p : Magnetic.Sample) : Magnetic.Sample :=
  ((p.1.1,fun j => p.1.2 (if j.1 ∈ W then (j.1,0) else j)),p.2)

theorem relabel_preserving (W : Finset Site) (v : Site → ℝ) :
    MeasurePreserving (relabel W v) base base :=
  ((MeasurePreserving.id White.spins).prod
    (permute_preserving (Heat.noise (Fin 2)) (exchange W v))).prod (MeasurePreserving.id bits)

theorem measurable_still (W : Finset Site) : Measurable (still W) :=
  ((measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun j =>
    (measurable_pi_apply (if j.1 ∈ W then (j.1,(0 : ℝ)) else j)).comp
      (measurable_snd.comp measurable_fst))).prodMk measurable_snd

/-- One label at each site of a finite set. -/
def tags (W : Finset Site) (v : Site → ℝ) : Finset White.Tag := W.image fun z => (z,v z)

variable {W J : Finset Site} {D : Finset White.Tag} {A : Finset Magnetic.Tag} {v : Site → ℝ}
  {f : Magnetic.Sample → ℝ}

theorem relabel_still (hd : ∀ j ∈ D, j.1 ∉ W) (hf : Magnetic.On J (D ∪ tags W v) A f)
    (p : Magnetic.Sample) : f (relabel W v p) = f (still W p) := by
  refine hf _ _ (fun _ _ => rfl) (fun j hj => ?_) fun _ _ => rfl
  rcases mem_union.mp hj with h | h
  · simp only [relabel,still,exchange,Equiv.coe_fn_mk,ite_eq_right (hd j h),Equiv.refl_apply]
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    simp only [relabel,still,exchange,Equiv.coe_fn_mk,ite_eq_left hz,Equiv.swap_apply_right]

/-- The mean of a function of the moving labels at fixed coordinates. The
other labels are fixed, and none of them is at a site of W. -/
theorem integral_still (hd : ∀ j ∈ D, j.1 ∉ W) (hm : Measurable f)
    (hf : Magnetic.On J (D ∪ tags W v) A f) :
    (∫ p, f p ∂base) = ∫ p, f (still W p) ∂base := by
  have h := relabel_preserving W v
  refine Eq.trans ?_ (integral_congr_ae (.of_forall fun p => relabel_still hd hf p))
  conv_lhs => rw [← h.map_eq]
  exact integral_map h.measurable.aemeasurable hm.aestronglyMeasurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable
end

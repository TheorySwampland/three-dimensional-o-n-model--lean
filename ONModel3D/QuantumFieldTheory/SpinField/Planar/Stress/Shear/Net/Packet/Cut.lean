module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Truncate a magnetic window packet before integrating in a
Hilbert space. Integrability of its scalar Gram kernel is sufficient,
even when the packet has no integrable pointwise norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet

open Filter MeasureTheory
open scoped Topology RealInnerProductSpace

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
  {f : X → E} {g : Y → E}

def region (μ : Measure X) [SigmaFinite μ] (f : X → E) (n : ℕ) :=
  spanningSets μ n ∩ {x | ‖f x‖ ≤ (n:ℝ)}

def cut (μ : Measure X) [SigmaFinite μ] (f : X → E) (n : ℕ) :=
  (region μ f n).indicator f

omit [InnerProductSpace ℝ E] in
theorem region_measurable (hf : StronglyMeasurable f) (n : ℕ) :
    MeasurableSet (region μ f n) :=
  (measurableSet_spanningSets μ n).inter (measurableSet_le hf.norm.measurable measurable_const)

omit [InnerProductSpace ℝ E] in
theorem cut_integrable (hf : StronglyMeasurable f) (n : ℕ) :
    Integrable (cut μ f n) μ := by
  rw [cut, integrable_indicator_iff (region_measurable hf n)]
  exact IntegrableOn.of_bound ((measure_mono Set.inter_subset_left).trans_lt
    (measure_spanningSets_lt_top μ n)) hf.aestronglyMeasurable n
    ((ae_restrict_mem (region_measurable hf n)).mono fun _ hx => hx.2)

omit [InnerProductSpace ℝ E] in
theorem cut_eventually (μ : Measure X) [SigmaFinite μ] (f : X → E) (x : X) :
    ∀ᶠ n in atTop, cut μ f n x = f x := by
  filter_upwards [eventually_mem_spanningSets μ x, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ‖f x‖)] with n hn he
  exact Set.indicator_of_mem (s := region μ f n) ⟨hn, he⟩ _

def gram (f : X → E) (g : Y → E) (p : X × Y) : ℝ := ⟪f p.1, g p.2⟫

theorem cut_le (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (f : X → E) (g : Y → E) (n m : ℕ) (p : X × Y) :
    ‖gram (cut μ f n) (cut ν g m) p‖ ≤ ‖gram f g p‖ := by
  simp only [gram, cut, Set.indicator]
  split_ifs <;> simp

omit [SigmaFinite μ] [SigmaFinite ν] in
theorem gram_integrable (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (gram f g) (μ.prod ν) :=
  Integrable.op_fst_snd (op := fun x y : E => ⟪x,y⟫) continuous_inner
    ⟨1,fun x y => by rw [one_mul]; exact norm_inner_le_norm _ _⟩ hf hg

theorem inner_eq [CompleteSpace E] (hf : Integrable f μ) (hg : Integrable g ν) :
    ⟪∫ x, f x ∂μ, ∫ y, g y ∂ν⟫ = ∫ p, gram f g p ∂μ.prod ν := by
  rw [integral_prod _ (gram_integrable hf hg), real_inner_comm, ← integral_inner hf]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change ⟪∫ y, g y ∂ν,f x⟫ = ∫ y, ⟪f x,g y⟫ ∂ν
    rw [real_inner_comm, integral_inner hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyChain
public import Mathlib.Probability.Kernel.Composition.KernelLemmas

/-! Discard two independent hidden reports after separately processing each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

variable {Z A B Q P : Type} [MeasurableSpace Z] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace Q] [MeasurableSpace P]

/-- The public record is accompanied by both residuals and the outer spins. -/
abbrev View (Z A B Q : Type) := ((Z × A) × B) × Q

def keep (w : View Z A B Q) : Z × Q := (w.1.1.1,w.2)
def right (w : (Z × A) × B) : Z × B := (w.1.1,w.2)
def left (w : View Z A B Q) : Z × A := w.1.1

@[fun_prop]
theorem measurable_keep : Measurable (@keep Z A B Q) :=
  measurable_fst.fst.fst.prodMk measurable_snd

@[fun_prop]
theorem measurable_right : Measurable (@right Z A B) :=
  measurable_fst.fst.prodMk measurable_snd

@[fun_prop]
theorem measurable_left : Measurable (@left Z A B Q) := measurable_fst.fst

variable (μ : Measure Z) [IsFiniteMeasure μ]
    (k : Kernel Z A) (l : Kernel Z B) (q : Kernel (Z × B) Q) (p : Kernel (Z × A) P)
    [IsMarkovKernel k] [IsMarkovKernel l] [IsMarkovKernel q] [IsMarkovKernel p]

def outside : Measure (View Z A B Q) :=
  ((μ ⊗ₘ k) ⊗ₘ l.comap Prod.fst measurable_fst) ⊗ₘ q.comap right measurable_right

instance outside_finite : IsFiniteMeasure (outside μ k l q) := by
  unfold outside
  infer_instance

private theorem product_integral {f : Z × Q → ℝ≥0∞} {g : Z × A → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ w, f (keep w) * g (left w) ∂outside μ k l q) =
      ∫⁻ z, (∫⁻ b, ∫⁻ y, f (z,y) ∂q (z,b) ∂l z) * (∫⁻ a, g (z,a) ∂k z) ∂μ := by
  have h : Measurable (fun w : View Z A B Q => f (keep w) * g (left w)) :=
    (hf.comp measurable_keep).mul (hg.comp measurable_left)
  unfold outside
  rw [Measure.lintegral_compProd h, Measure.lintegral_compProd
    (h.lintegral_kernel_prod_right' (κ := q.comap right measurable_right)),
    Measure.lintegral_compProd (by fun_prop)]
  refine lintegral_congr fun z => ?_
  simp only [keep, left, right, Kernel.comap_apply]
  have hq : Measurable (fun b => ∫⁻ y, f (z,y) ∂q (z,b)) :=
    Measurable.lintegral_kernel_prod_right'' (η := q) (a := z)
      (f := fun w => f (z,w.2)) (hf.comp (measurable_const.prodMk measurable_snd))
  have hf' : Measurable (fun y => f (z,y)) := hf.comp measurable_prodMk_left
  have hg' : Measurable (fun a => g (z,a)) := hg.comp measurable_prodMk_left
  simp_rw [lintegral_mul_const _ hf', lintegral_mul_const _ hq, lintegral_const_mul _ hg']

theorem collapse :
    (outside μ k l q ⊗ₘ p.comap left measurable_left).map (Prod.map keep id) =
      (outside μ k l q).map keep ⊗ₘ (k ⊗ₖ p).snd.comap Prod.fst measurable_fst := by
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply (measurable_keep.prodMap measurable_id) (hs.prod ht)]
  change (outside μ k l q ⊗ₘ p.comap left measurable_left) ((keep ⁻¹' s) ×ˢ t) = _
  rw [Measure.compProd_apply_prod (measurable_keep hs) ht,
    Measure.compProd_apply_prod hs ht, ← lintegral_indicator (measurable_keep hs),
    ← lintegral_indicator hs, lintegral_map
      (((k ⊗ₖ p).snd.comap Prod.fst measurable_fst).measurable_coe ht |>.indicator hs)
      measurable_keep]
  let f := s.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hs
  have he (u : View Z A B Q) :
      (keep ⁻¹' s).indicator (fun w => (p.comap left measurable_left) w t) u =
        f (keep u) * p (left u) t := by
    by_cases h : keep u ∈ s <;> simp [f, h]
  have he' (u : View Z A B Q) :
      s.indicator (fun w => (k ⊗ₖ p).snd w.1 t) (keep u) =
        f (keep u) * (k ⊗ₖ p).snd (left u).1 t := by
    by_cases h : keep u ∈ s
    · rw [Set.indicator_of_mem h, show f (keep u) = 1 from Set.indicator_of_mem h _, one_mul]
      rfl
    · simp [f,h]

  have hg : Measurable (fun w : Z × A => (k ⊗ₖ p).snd w.1 t) :=
    ((k ⊗ₖ p).snd.measurable_coe ht).comp measurable_fst
  change _ = ∫⁻ u, s.indicator (fun w : Z × Q => (k ⊗ₖ p).snd w.1 t) (keep u) ∂outside μ k l q
  rw [lintegral_congr he, lintegral_congr he',
    product_integral μ k l q hf (p.measurable_coe ht), product_integral μ k l q hf hg]
  refine lintegral_congr fun z => ?_
  have hz : (k ⊗ₖ p).snd z t = ∫⁻ a, p (z,a) t ∂k z := by
    rw [Kernel.snd_apply' _ _ ht, Kernel.compProd_apply (measurable_snd ht)]
    rfl
  simp only [lintegral_const, measure_univ, mul_one, hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end

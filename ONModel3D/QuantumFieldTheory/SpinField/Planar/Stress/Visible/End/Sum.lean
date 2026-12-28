module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Integral

/-! Transfer a tested finite sum from exact one-end readings to
their common slice. Integrability is needed only eventually in the
width, so the estimate carries no hypothesis at large widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open Insertion.Radial (Space Lowest)

variable {ι κ τ σ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
    {μ : FieldLaw 2} {K : Kernel 2} {Δ p Z : ℝ}
    {u v : Space (magneticExtension K) Δ} {C : Table τ}

namespace Table

theorem transfer_sum {P Q : σ → Spacing → Point 2 → ℝ} {α : σ → Point 2 → ℝ}
    (hP : ∀ i, ∀ r : Spacing, r.val ≤ 1/32 → Integrable (fun x => α i x * P i r x))
    (hQ : ∀ i, ∀ r : Spacing, r.val ≤ 1/32 → Integrable (fun x => α i x * Q i r x))
    (he : ∀ i, Tendsto (fun r => ∫ x, α i x * (Q i r x - P i r x)) atBot (𝓝 0))
    (h : Tendsto (fun r => ∫ x, ∑ i, P i r x * α i x) atBot (𝓝 Z)) :
    Tendsto (fun r => ∫ x, ∑ i, Q i r x * α i x) atBot (𝓝 Z) := by
  have ht := tendsto_finsetSum Finset.univ fun i _ => he i
  rw [Finset.sum_const_zero] at ht
  have hv := ht.add h
  rw [zero_add] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_le_atBot (⟨1/32, by norm_num⟩ : Spacing)] with r hr
  simp_rw [fun i x => mul_comm (P i r x) (α i x), fun i x => mul_comm (Q i r x) (α i x)]
  rw [integral_finsetSum _ (fun i _ => hP i r hr),
    integral_finsetSum _ (fun i _ => hQ i r hr), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_sub]
  rw [integral_sub (hQ i r hr) (hP i r hr), sub_add_cancel]

theorem left_sum_limit (hl : MagneticLaw μ K Δ) (hp : 9 < p)
    {A : σ → Table ι} {B : Table κ} {V : σ → Space (magneticExtension K) Δ}
    (ha : ∀ i, (A i).Represents (magneticExtension K) Δ p (V i))
    (hb : B.valid) (hd : C.Represents (magneticExtension K) Δ p v)
    (α : σ → Point 2 → ℝ) (hα : ∀ i, Continuous (α i)) (hs : ∀ i, tsupport (α i) ⊆ ringRegion)
    (h : Tendsto (fun r => ∫ x, ∑ i,
      finite (magneticExtension K) Δ r (V i) B C x 0 * α i x) atBot (𝓝 Z)) :
    Tendsto (fun r => ∫ x, ∑ i, slice (magneticExtension K) Δ r (A i) B v x * α i x)
      atBot (𝓝 Z) :=
  transfer_sum (P := fun i r x => finite (magneticExtension K) Δ r (V i) B C x 0)
    (Q := fun i r x => slice (magneticExtension K) Δ r (A i) B v x) (α := α)
    (fun i _ hr => finite_integrable hl hb hd.valid hr (hα i) (hs i) (V i))
    (fun i _ hr => slice_integrable hl (ha i).valid hb hr (hα i) (hs i) v)
    (fun i => left_limit hl hp (ha i) hb hd (hα i) (hs i)) h

theorem right_sum_limit (hl : MagneticLaw μ K Δ) (hp : 9 < p)
    {A : Table ι} {B : σ → Table κ} {V : σ → Space (magneticExtension K) Δ}
    (ha : A.valid) (hb : ∀ i, (B i).Represents (magneticExtension K) Δ p (V i))
    (hd : C.Represents (magneticExtension K) Δ p v) (hv : Lowest v)
    (α : σ → Point 2 → ℝ) (hα : ∀ i, Continuous (α i)) (hs : ∀ i, tsupport (α i) ⊆ ringRegion)
    (h : Tendsto (fun r => ∫ x, ∑ i,
      finite (magneticExtension K) Δ r (V i) A C (-x) 0 * α i x) atBot (𝓝 Z)) :
    Tendsto (fun r => ∫ x, ∑ i, slice (magneticExtension K) Δ r A (B i) v x * α i x)
      atBot (𝓝 Z) :=
  transfer_sum (P := fun i r x => finite (magneticExtension K) Δ r (V i) A C (-x) 0)
    (Q := fun i r x => slice (magneticExtension K) Δ r A (B i) v x) (α := α)
    (fun i _ hr => finite_neg_integrable hl ha hd.valid hr (hα i) (hs i) (V i))
    (fun i _ hr => slice_integrable hl ha (hb i).valid hr (hα i) (hs i) v)
    (fun i => right_limit hl hp ha (hb i) hd hv (hα i) (hs i)) h

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end

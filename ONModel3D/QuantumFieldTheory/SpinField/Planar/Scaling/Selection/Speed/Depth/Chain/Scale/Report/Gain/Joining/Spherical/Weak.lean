module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Test

/-! Extend convergence of scalar point pairings to smooth magnetic window polynomials, using only separated supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter Multiple.Expansion.Window
open Insertion.Radial (Good state)
open Stress.Shear.Net.Window (mass state_measurable)
open Network.Flow.Cut (Label Combination evaluate_single norm_of_pair)
open scoped Topology

variable {I : Type*} {l : Filter I} [l.IsCountablyGenerated] {k : I → Kernel 2} {δ : I → ℝ}
    {v : ∀ i, Hall (k i) (δ i)} {v₀ : Hall K Δ}
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hi : ∀ᶠ i in l, (magneticExtension (k i)).IsConformal (fun _ => δ i))
    (hb : CompactBound l k δ)

include hc hi hb

theorem Weak.window_pair (h : Weak l v v₀) (w : Word) :
    Tendsto (fun i => ⟪v i,w.vector (magneticExtension (k i)) (δ i)⟫) l
      (𝓝 ⟪v₀,w.vector (magneticExtension K) Δ⟫) := by
  obtain ⟨C,hC⟩ := h.1
  obtain ⟨F,hF,he⟩ := hb.envelope w
  let Y (i : I) (y : Config 2 w.n) :=
    Window.mass w.f y * ⟪v i,state (magneticExtension (k i)) (δ i) w.l y⟫
  have hu : (fun i => ∫ y, Y i y) =ᶠ[l]
      (fun i => ⟪v i,w.vector (magneticExtension (k i)) (δ i)⟫) :=
    hi.mono fun i hi' => (inner_window hi' w.l w.valid (v i)).symm
  apply Tendsto.congr' hu
  rw [Word.vector,inner_window hc w.l w.valid]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => C * F y) ?_ ?_
    (hF.const_mul C) (.of_forall fun y => ?_)
  · filter_upwards [hi] with i hi'
    exact ((mass_continuous w).stronglyMeasurable.mul
      (stronglyMeasurable_const.inner (state_measurable hi' w.l))).aestronglyMeasurable
  · filter_upwards [he,hC] with i hi' hC'
    refine .of_forall fun y => ?_
    dsimp only [Y]
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul hC' (hi' y) (by positivity) ((norm_nonneg _).trans hC')
  · by_cases hy : Window.mass w.f y = 0
    · change Tendsto (fun i => Window.mass w.f y * _) l (𝓝 (Window.mass w.f y * _))
      simp only [hy,zero_mul]
      exact tendsto_const_nhds
    exact (h.against w.l (w.valid.good (w.valid.support (subset_tsupport _ hy)))).const_mul _

theorem Weak.smooth_pair (h : Weak l v v₀) (p : Polynomial) :
    Tendsto (fun i => ⟪v i,smooth (k i) (δ i) p⟫) l (𝓝 ⟪v₀,smooth K Δ p⟫) := by
  simp only [smooth,Finsupp.linearCombination_apply,Finsupp.sum,inner_sum,real_inner_smul_right]
  exact tendsto_finsetSum _ fun w _ => (h.window_pair hc hi hb w).const_mul _

variable (hp : ∀ x y : Combination,
    Tendsto (fun i => ⟪labels (k i) (δ i) x,labels (k i) (δ i) y⟫) l
      (𝓝 ⟪labels K Δ x,labels K Δ y⟫))

include hp

omit hc hi hb [l.IsCountablyGenerated] in
theorem weak_labels (x : Combination) :
    Weak l (fun i => labels (k i) (δ i) x) (labels K Δ x) := by
  refine ⟨⟨_,(norm_of_pair (hp x x)).eventually_le_const (lt_add_one _)⟩,fun w => ?_⟩
  simpa only [labels,evaluate_single,one_smul] using hp x (Finsupp.single w 1)

theorem weak_word (w : Word) :
    Weak l (fun i => w.vector (magneticExtension (k i)) (δ i)) (w.vector (magneticExtension K) Δ) := by
  refine ⟨hb.norm w,fun a => ?_⟩
  have ht := (weak_labels hp (Finsupp.single a 1)).window_pair hc hi hb w
  simp only [labels,evaluate_single,one_smul] at ht
  rw [real_inner_comm]
  exact ht.congr (fun _ => real_inner_comm ..)

theorem smooth_pair_limit (p q : Polynomial) :
    Tendsto (fun i => ⟪smooth (k i) (δ i) p,smooth (k i) (δ i) q⟫) l
      (𝓝 ⟪smooth K Δ p,smooth K Δ q⟫) := by
  have hw (w : Word) := (weak_word hc hi hb hp w).smooth_pair hc hi hb q
  simp only [smooth_table _ _ p,tables,Table.vector_ofWords,sum_inner,real_inner_smul_left]
  exact tendsto_finsetSum _ fun w _ => (hw _).const_mul _

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end

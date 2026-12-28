module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Detector

/-! Transfer a local, ordinary L² estimate to the continuum
translation experiment. The scale index can depend on the mesh.
Uniform smallness of the radii and a bound on the sum of the costs
suffice for the argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open Scaling.Collision

variable {μ : FieldLaw 2} {hm : HasProducts μ} {B D : ℝ}

def Support.Estimate (S : Support) (hm : HasProducts μ) (C B : ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ),
    ∀ x ∈ S.region, ∀ f g : RealTest, tsupport ⇑f ⊆ S.left → tsupport ⇑g ⊆ S.right →
      (∫ y, |f y|) ≤ C → (∫ y, |g y|) ≤ C → ∀ k : Fin 3,
      ∀ P ∈ localSpace μ x t, Symmetry hm x f g k P →
        ‖⟪P,probe hm f g 0⟫‖ ≤ L * (Real.sqrt B + ε) * (t ^ (3 - k.val) * ‖P‖)

namespace Detector

variable (T : Detector hm D)

def read (h : ℝ) (x : Point 2) :=
  ∑ j ∈ T.active h, ∑ k, ⟪T.P h j k x,probe hm (T.f h) (T.g h) 0⟫

theorem read_bound (hs : T.toSupport.Estimate hm T.C B) :
    ∃ L : ℝ, 0 < L ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ x ∈ T.region, ‖T.read h x‖ ≤ L * (Real.sqrt B + ε) := by
  obtain ⟨L, hL, h⟩ := hs
  refine ⟨3*L*T.C, mul_pos (by positivity) T.positive, fun ε hε => ?_⟩
  obtain ⟨δ,hδ,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h ε hε)
  filter_upwards [T.windows, T.total, T.local_reading, T.small δ hδ]
    with t hw hC hr ht x hx
  let M := L * (Real.sqrt B + ε)
  have hM : 0 < M := by unfold M; positivity
  have he (j) (hj : j ∈ T.active t) (k : Fin 3) :
      ‖⟪T.P t j k x,probe hm (T.f t) (T.g t) 0⟫‖ ≤ M * T.cost t j := by
    obtain ⟨hp,hy,hb⟩ := hr j hj k x hx
    exact (hs (ht j hj) x hx _ _ hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 k _ hp hy).trans
      (mul_le_mul_of_nonneg_left hb hM.le)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun j hj => (norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun k _ => he j hj k)))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hC hM.le) (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  unfold M
  ring

theorem upper (hs : T.toSupport.Estimate hm T.C B) :
    ∃ L : ℝ, 0 < L ∧ |D| ≤ L * Real.sqrt B := by
  obtain ⟨L, hL, hl⟩ := T.read_bound hs
  let A := L * volume.real T.region + 1
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA,?_⟩
  have hr : Tendsto (fun ε => A * (Real.sqrt B + ε)) (𝓝[>] (0:ℝ)) (𝓝 (A * Real.sqrt B)) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero] using (ht.const_add (Real.sqrt B)).const_mul A
  apply ge_of_tendsto hr
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  rw [← Real.norm_eq_abs]
  apply le_of_tendsto T.response.norm
  filter_upwards [hl ε hε] with h hh
  refine (norm_setIntegral_le_of_norm_le_const T.compact.measure_lt_top hh).trans ?_
  unfold A
  nlinarith only [hε, Real.sqrt_nonneg B]

theorem shear_pos (hs : T.toSupport.Estimate hm T.C B) (hd : D ≠ 0) : 0 < B := by
  obtain ⟨L,hL,hl⟩ := T.upper hs
  have hn := (abs_pos.mpr hd).trans_le hl
  exact Real.sqrt_pos.mp (pos_of_mul_pos_right hn hL.le)

end Detector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end

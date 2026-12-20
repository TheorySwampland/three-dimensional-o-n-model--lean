module

public import ONModel3D.StatisticalMechanics.Lateral.Rank
public import ONModel3D.StatisticalMechanics.Prism.Insertion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The single-window action in ising-ii/lateral.md, lines 16–24.
An arbitrary continuous weight on the complementary coordinates can
remain in the integral while the insertion acts on the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open MeasureTheory Prism Prism.Spectrum

variable {N : ℕ+} {S B : Finset Site}

def anti (β : ℝ) (a d : C(Pattern N S,ℝ)) : C(Pattern N S × Pattern N S,ℝ) :=
  insertion β a d - insertion β d a

theorem integral_rank (h : S ⊆ B) (β : ℝ) (a d : C(Pattern N S,ℝ))
    (G : C(Pattern N B,ℝ)) (x : Pattern N B) (w : C(Pattern N (B \ S),ℝ)) :
    (∫ y, kernel N B β x y *
      (w (cut Finset.sdiff_subset y) * (insertion β a d (cut h x, cut h y) * G y))
      ∂reference N B) =
    ∫ y, kernel N B β x y * (w (cut Finset.sdiff_subset y) * rank h β a d G y)
      ∂reference N B := by
  let W := kernel N (B \ S) β (cut Finset.sdiff_subset x) * w
  calc
    _ = transform N S β a (cut h x) * ∫ y, G y *
          (transform N S β d (cut h y) * W (cut Finset.sdiff_subset y)) ∂reference N B := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      rw [kernel_split h, insertion_apply]
      simp only [W, ContinuousMap.mul_apply]
      have hk := (kernel_pos β (cut h x) (cut h y)).ne'
      field_simp
    _ = (∫ z, (a * kernel N S β (cut h x)) z ∂reference N S) *
          ∫ z, (contract h β d G * W) z ∂reference N (B \ S) := by
      rw [integral_contract h, transform_apply]
      simp only [ContinuousMap.mul_apply, kernel_symm β (cut h x)]
    _ = _ := by
      rw [← Prism.Spectrum.integral_cut h]
      apply integral_congr_ae
      filter_upwards with y
      rw [kernel_split h]
      simp only [rank, tensor, W, ContinuousMap.mul_apply, ContinuousMap.comp_apply]
      ac_rfl

theorem integral_skew (h : S ⊆ B) (β : ℝ) (a d : C(Pattern N S,ℝ)) (t : ℝ)
    (G : C(Pattern N B,ℝ)) (x : Pattern N B) (w : C(Pattern N (B \ S),ℝ)) :
    (∫ y, kernel N B β x y * (w (cut Finset.sdiff_subset y) *
        (1 + t * anti β a d (cut h x, cut h y)) * G y) ∂reference N B) =
    ∫ y, kernel N B β x y * (w (cut Finset.sdiff_subset y) *
        (G + t • skew h β a d G) y) ∂reference N B := by
  let W := w.comp (cut (Finset.sdiff_subset : B \ S ⊆ B))
  let Q (u v : C(Pattern N S,ℝ)) := (insertion β u v).comp
    (⟨fun y => (cut h x, cut h y), continuous_const.prodMk (cut h).continuous⟩ :
      C(Pattern N B, Pattern N S × Pattern N S))
  have ht (H : C(Pattern N B,ℝ)) :
      transform N B β (W * H) x = ∫ y, kernel N B β x y *
        (w (cut Finset.sdiff_subset y) * H y) ∂reference N B := by
    rw [transform_apply]
    apply integral_congr_ae
    filter_upwards with y
    rw [kernel_symm β y x, mul_comm]
    rfl
  have hr (u v : C(Pattern N S,ℝ)) :
      transform N B β (W * (Q u v * G)) x = transform N B β (W * rank h β u v G) x := by
    rw [ht, ht]
    exact integral_rank h β u v G x w
  calc
    _ = transform N B β (W * (G + t • (Q a d * G - Q d a * G))) x := by
      rw [ht]
      apply integral_congr_ae
      filter_upwards with y
      simp only [anti, Q, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.sub_apply, ContinuousMap.mul_apply, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, smul_eq_mul]
      ring
    _ = transform N B β (W * (G + t • skew h β a d G)) x := by
      simp only [skew, mul_add, mul_smul_comm, mul_sub, map_add, map_smul, map_sub,
        ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply, hr]
    _ = _ := ht _

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
end

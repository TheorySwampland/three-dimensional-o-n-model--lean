module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Mono
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! Covering one of the two source sets costs at most the sum over
the covering sets. No disjointness between pieces is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open XY.Current (internalBonds mem_internal)

open Stiffness.Slab Susceptibility.Ray
open NonGaussian.Threshold (betaChi_pos)

variable {D S T : Finset Site} {t : ℝ} {ι : Type} [Fintype ι]

theorem supported_nonneg (D S : Finset Site) (ht : 0 ≤ t) :
    0 ≤ supported D S t := by
  intro x
  simp only [Pi.zero_apply, supported]
  split
  · exact ht
  · exact le_rfl

theorem boundary_nonneg (D K : Finset Site) : 0 ≤ boundary D K := by
  intro x
  exact Finset.sum_nonneg fun _ _ => add_nonneg
    (ite_nonneg betaChi_pos.le le_rfl) (ite_nonneg betaChi_pos.le le_rfl)

theorem supported_mono {S' : Finset Site} (h : S ⊆ S') (ht : 0 ≤ t) :
    supported D S t ≤ supported D S' t := by
  intro x
  by_cases hx : x.val ∈ S
  · simp [supported, hx, h hx]
  · simp only [supported, ite_eq_right hx]
    split
    · exact ht
    · exact le_rfl

theorem latticeCross_cover (U : ι → Finset Site) (ht : 0 ≤ t)
    (hU : ∀ i, U i ⊆ T) (hT : ∀ y ∈ T, ∃ i, y ∈ U i) :
    latticeCross D (supported D S t) (supported D T t) ≤
      ∑ i, latticeCross D (supported D S t) (supported D (U i) t) := by
  let a := supported D S t
  let b := supported D T t
  let w (i : ι) := supported D (U i) t
  let F (d : ↥D → ℝ) (x y : ↥D) :=
    a x * d y * Susceptibility.Ray.T (start D) (stop D) (fun _ => betaChi) (a + d) x y
  have ha : 0 ≤ a := supported_nonneg _ _ ht
  have hw (i : ι) : 0 ≤ w i := supported_nonneg _ _ ht
  change (∑ x, ∑ y, F b x y) ≤ ∑ i, ∑ x, ∑ y, F (w i) x y
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  refine Finset.sum_le_sum fun y _ => ?_
  have hnon (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ F (w i) x y :=
    mul_nonneg (mul_nonneg (ha x) (hw i y)) (kernel_nonneg (by decide)
      (fun _ => betaChi_pos.le) _ _)
  by_cases hy : y.val ∈ T
  · obtain ⟨i, hi⟩ := hT _ hy
    refine le_trans ?_ (Finset.single_le_sum hnon (Finset.mem_univ i))
    have he : b y = w i y := by simp [b,w,supported,hy,hi]
    unfold F
    rw [he]
    exact mul_le_mul_of_nonneg_left
      (kernel_anti (by decide) (by decide) (by decide) (fun _ => betaChi_pos.le)
        (add_nonneg ha (hw i)) (add_le_add le_rfl (supported_mono (hU i) ht)) x y)
      (mul_nonneg (ha x) (hw i y))
  · have he : F b x y = 0 := by simp [F,b,supported,hy]
    rw [he]
    exact Finset.sum_nonneg hnon

theorem uniformCross_cover (U : ι → Finset Site) (hU : ∀ i, U i ⊆ T)
    (hT : ∀ y ∈ T, ∃ i, y ∈ U i) {C : ℝ} (hbound : ∀ i, UniformCross D S (U i) C) :
    UniformCross D S T (Fintype.card ι * C) := by
  intro t ht
  refine (latticeCross_cover U ht.le hU hT).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hbound i t ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end

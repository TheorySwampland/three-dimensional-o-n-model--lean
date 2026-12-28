module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tuple
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Density.Extension
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component

/-! The square of an exterior polynomial is a pure word with twice as many
magnetic slots. A coincidence constraint on one copy is contained in
the same coincidence constraint on the full word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

open NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ} {Y : Finset (Fin n → Site)} {q : (Fin n → Site) → ℝ} {b : Spacing}

theorem component_majorant {g : SpinTest 2} (hg : HasCompactSupport ⇑g) (i : Fin 2) :
    ∃ u : RealTest, HasCompactSupport ⇑u ∧ ∀ x, |g x i| ≤ u x := by
  have hc : HasCompactSupport ⇑(projectTest (N := 2) i g) :=
    hg.comp_left (g := fun v : SpinSpace 2 => v i) rfl
  obtain ⟨u, v, hu, hv, hp, hq, he⟩ :=
    LeeYang.compact_sub_nonneg_compact (projectTest (N := 2) i g) hc
  refine ⟨u + v, hu.add hv, fun x => ?_⟩
  change |projectTest (N := 2) i g x| ≤ u x + v x
  rw [he, sub_apply]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hp x), abs_of_nonneg (hq x)])

theorem spinKernel_nonneg (hν : HasPositiveSpinMoments ν) (z : Spacing → Spacing)
    (b : Spacing) (l : Fin n → Fin 2) (y : Fin n → Site) :
    0 ≤ spinKernel ν z b l y := by
  simp only [spinKernel, spinWord, Finset.prod_mul_distrib, integral_const_mul, Fin.prod_const]
  exact mul_nonneg (pow_nonneg (z b).property.le _) (hν _ l y)

private theorem mask_suffix (n m r : ℕ) (v : Config 2 (n + m)) :
    pairMask (n + m) r v ≤ pairMask n r (fun i => v (i.addNat m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (Fin.tail v)
    exact (mul_le_of_le_one_left (pairMask_mem_Icc (n+m) r (Fin.tail v)).1
      (centerMask_mem_Icc (n+m) r v).2).trans h

theorem pairMask_append_right (r : ℕ) (v : Config 2 (n+n)) :
    pairMask (n+n) r v ≤ pairMask n r (fun i => v (Fin.natAdd n i)) := by
  simpa only [Fin.natAdd_eq_addNat] using mask_suffix n n r v

theorem magneticWeight_append (g : Fin n → RealTest) (v : Config 2 (n+n)) :
    magneticWeight (Fin.append g g) v =
      magneticWeight g (fun i => v (Fin.castAdd n i)) *
        magneticWeight g (fun i => v (Fin.natAdd n i)) := by
  unfold magneticWeight
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem polynomial_square (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2)
    (Y : Finset (Fin n → Site)) (q : (Fin n → Site) → ℝ) :
    (∫ σ, polynomial z b l Y q σ ^ 2 ∂ν.toMeasure) =
      ∑ y ∈ Y, ∑ y' ∈ Y, q y * q y' *
        spinKernel ν z b (Fin.append l l) (Fin.append y y') := by
  let F (u v : Fin n → Site) := spinWord z b (Fin.append l l) (Fin.append u v)
  have hi (u v) := ((spinWord_bounded z b (Fin.append l l)
    (Fin.append u v)).integrable ν).const_mul (q u * q v)
  have he (σ : SpinConfiguration 2) :
      polynomial z b l Y q σ ^ 2 =
        ∑ u ∈ Y, ∑ v ∈ Y, q u * q v * F u v σ := by
    rw [sq, polynomial, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [mul_mul_mul_comm]
    unfold F spinWord
    rw [Fin.prod_univ_add (a := n) (b := n)]
    simp only [Fin.append_left, Fin.append_right]
  simp only [he]
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ fun v _ => hi u v)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ (fun v _ => hi u v)]
  simp only [integral_const_mul, spinKernel]

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Valuation.Adic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.MvPowerSeries.Equiv

/-! A finite family of congruences modulo convergent ideals can be
glued by simultaneous approximation. This also gives exactness of
extension for the finite intersection needed at the branches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch

open IsLocalRing MvPolynomial Selection.Valuation
open UniqueCFT.Rigidity.Approx (convergent)

variable {ι κ : Type} [Fintype ι] [Finite κ] (I : κ → Ideal (convergent ι))

theorem interpolate (p : κ → convergent ι) {x : MvPowerSeries ι ℂ}
    (hx : ∀ i, x - inclusion ι (p i) ∈ (I i).map (inclusion ι)) (N : ℕ) :
    ∃ y : convergent ι, (∀ i, y - p i ∈ I i) ∧
      x - inclusion ι y ∈ maximalIdeal (MvPowerSeries ι ℂ) ^ N := by
  classical
  choose s hs c hc using fun i =>
    (Submodule.mem_span_image_iff_exists_fun (MvPowerSeries ι ℂ) (v := inclusion ι)
      (s := (I i : Set (convergent ι)))).mp (hx i)
  let L := Option (Σ i, ↥(s i))
  let P (i : κ) : MvPolynomial L (convergent ι) :=
    X none - C (p i) - ∑ j : s i, X (some ⟨i,j⟩) * C j.val
  let z : L → MvPowerSeries ι ℂ := fun r => r.elim x fun l => c l.1 l.2
  have he (i : κ) : eval₂Hom (inclusion ι) z (P i) = 0 := by
    simp only [P,map_sub,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X']
    exact sub_eq_zero.mpr (hc i).symm
  obtain ⟨y,hy,ht⟩ := approximate N P z he
  refine ⟨y none,fun i => ?_,ht none⟩
  have hm := hy i
  simp only [P,map_sub,map_sum,map_mul,eval_C,eval_X,sub_eq_zero] at hm
  rw [hm]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hs i j.property)

theorem map_intersection :
    (⨅ i, I i).map (inclusion ι) = ⨅ i, (I i).map (inclusion ι) := by
  refine le_antisymm (le_iInf fun i => Ideal.map_mono (iInf_le _ i)) fun x hx => ?_
  apply mem_of_adic
  intro N
  have hm (i : κ) : x - inclusion ι 0 ∈ (I i).map (inclusion ι) := by
    rw [map_zero,sub_zero]
    exact Ideal.mem_iInf.mp hx i
  obtain ⟨y,hy,ht⟩ := interpolate I (fun _ => 0) hm N
  have h : y ∈ ⨅ i, I i := Ideal.mem_iInf.mpr fun i => by simpa only [sub_zero] using hy i
  exact ⟨_,Ideal.mem_map_of_mem _ h,ht⟩

theorem glue (p : κ → convergent ι) {x : MvPowerSeries ι ℂ}
    (hx : ∀ i, x - inclusion ι (p i) ∈ (I i).map (inclusion ι)) :
    ∃ y : convergent ι, x - inclusion ι y ∈ ⨅ i, (I i).map (inclusion ι) := by
  obtain ⟨y,hy,_⟩ := interpolate I p hx 0
  refine ⟨y,Ideal.mem_iInf.mpr fun i => ?_⟩
  have hm := Ideal.mem_map_of_mem (inclusion ι) (hy i)
  rw [map_sub] at hm
  simpa only [sub_sub_sub_cancel_right] using sub_mem (hx i) hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch
end

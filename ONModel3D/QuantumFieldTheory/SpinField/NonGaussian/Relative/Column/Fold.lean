module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Result

/-! Fold a centered box into the octant of a cell available from
the marked point. The factor four contraction gives direct comparison
by the axial bound even for points at a corner. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open MeasureTheory Encounter NearLeg Threshold
open Charge.Tail (radius radius_sub radius_le)
open Dipole.Label (Far)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {o x z : Site} {R : ℕ}

def fold (o x z : Site) : Site := fun i =>
  if o i + (z i).natAbs / (4:ℤ) ≤ x i then x i - (z i).natAbs / (4:ℤ)
    else x i + (z i).natAbs / (4:ℤ)

def tag (z : Site) : Fin 3 → Fin 8 := fun i =>
  ⟨(z i).natAbs % 4 + (if z i < 0 then 4 else 0),by split <;> omega⟩

theorem fold_mem (hx : x ∈ cube o R) (hz : z ∈ box R) : fold o x z ∈ cube o R := by
  refine mem_cube.mpr fun i => ?_
  have hi := mem_cube.mp hx i
  have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz i)
  unfold fold
  split <;> omega

theorem fold_dist (o x z : Site) : ‖x - fold o x z‖ ≤ (radius z:ℝ)/4 := by
  obtain ⟨i,hi⟩ := QFTInfra.LatticeMaximalCorrelation.exists_dist_eq_coord (x-fold o x z) 0
  rw [dist_zero_right,Pi.zero_apply,Int.cast_zero,sub_zero,← Int.cast_abs,
    Int.abs_eq_natAbs,Int.cast_natCast] at hi
  have hs := Finset.mem_Icc.mp
    (Fintype.mem_piFinset.mp (radius_le.mp (le_refl (radius z))) i)
  rw [hi,Pi.sub_apply,le_div_iff₀ (by norm_num)]
  have hu : (x i - fold o x z i).natAbs * 4 ≤ radius z := by unfold fold; split <;> omega
  exact_mod_cast hu

theorem fold_inj (o x : Site) : Function.Injective (fun z => (fold o x z, tag z)) := by
  intro z y h
  funext i
  have hu := congrArg Fin.val (congrFun (Prod.mk.inj h).2 i)
  have hv := congrFun (Prod.mk.inj h).1 i
  simp only [tag] at hu
  unfold fold at hv
  split_ifs at hu hv <;> omega

theorem row_lower (hν : IsFreeBoundaryState betaChi ν) (hx : x ∈ cube o R) :
    boxSum ν R ≤ 512 * ∑ y ∈ cube o R, twoPoint ν (x-y) := by
  let S := (cube o R) ×ˢ (Finset.univ : Finset (Fin 3 → Fin 8))
  have h : boxSum ν R ≤ ∑ p ∈ S, twoPoint ν (x-p.1) := by
    apply Finset.sum_le_sum_of_injOn (fun z => (fold o x z,tag z)) (fold_inj o x).injOn
    · intro p hp
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨fold_mem hx hz,Finset.mem_univ _⟩
    · intro z _
      exact (twoPoint_le_axial_of_norm hν (cast_radius z).le).trans
        (Charge.twoPoint_axis_le hν (Window.shell_natAbs (fold_dist o x z)))
    exact fun _ _ _ => twoPoint_nonneg hν _
  unfold S at h
  simp only [Finset.sum_product,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at h
  norm_num at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end

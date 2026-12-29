module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Chart.Tile
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A compact exterior window is a sum of six windows, each
supported strictly on one side of the central cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Critical QFTInfra.Foundation
open scoped Manifold ContDiff

abbrev Face := Fin 3 × Bool

def half (d : ℕ) (v : Face) : Set (Point 2) :=
  {x | 2 < (d:ℝ) * (if v.2 then x v.1 else -x v.1)}

theorem half_open (d : ℕ) (v : Face) : IsOpen (half d v) := by
  rcases v with ⟨i,b⟩
  cases b
  · simpa [half] using isOpen_lt continuous_const
      (continuous_const.mul (continuous_apply i).neg :
        Continuous (fun x : Point 2 => (d:ℝ) * -(x i)))
  · simpa [half] using isOpen_lt continuous_const
      (continuous_const.mul (continuous_apply i) :
        Continuous (fun x : Point 2 => (d:ℝ) * x i))

theorem half_cover (d : ℕ) : Chart.exterior d ⊆ ⋃ v, half d v := by
  rintro x ⟨i,hi⟩
  by_cases h : 0 ≤ x i
  · refine Set.mem_iUnion.mpr ⟨(i,true),?_⟩
    simpa [half,abs_of_nonneg h] using hi
  · refine Set.mem_iUnion.mpr ⟨(i,false),?_⟩
    simpa [half,abs_of_neg (lt_of_not_ge h)] using hi

variable {d : ℕ} {f : RealTest}

theorem partition (hf : HasCompactSupport ⇑f) (hs : tsupport ⇑f ⊆ Chart.exterior d) :
    ∃ f' : Face → RealTest, f = ∑ v, f' v ∧
      ∀ v, HasCompactSupport ⇑(f' v) ∧ tsupport ⇑(f' v) ⊆ half d v := by
  let E := tsupport ⇑f
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, Point 2)) (s := E) (isClosed_tsupport _) (half d) (half_open d)
    (hs.trans (half_cover d))
  have hm (v : Face) : ContDiff ℝ ∞ (p v) :=
    contMDiff_iff_contDiff.mp ((p v).contMDiff)
  let f' (v : Face) : RealTest :=
    (hf.mul_left (f := p v)).toSchwartzMap ((hm v).mul (f.smooth _))
  refine ⟨f', ?_, fun v => ?_⟩
  · ext x
    rw [sum_apply]
    change f x = ∑ v, p v x * f x
    rw [← Finset.sum_mul]
    by_cases h : x ∈ E
    · rw [p.sum_finsupport' x h (Finset.subset_univ _), one_mul]
    · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport h
      rw [hz,mul_zero]
  · have hc : tsupport ⇑(f' v) ⊆ tsupport ⇑f :=
      tsupport_mul_subset_right (f := p v) (g := ⇑f)
    have hs' : tsupport ⇑(f' v) ⊆ tsupport (p v) :=
      tsupport_mul_subset_left (f := p v) (g := ⇑f)
    exact ⟨hf.isCompact.of_isClosed_subset (isClosed_tsupport _) hc,hs'.trans (hp v)⟩

theorem cut_sub_sum (hf : HasCompactSupport ⇑f) {f' : Face → RealTest}
    (h' : ∀ v, HasCompactSupport ⇑(f' v)) (he : f = ∑ v, f' v)
    (L : ℕ) (w a c : ℝ) (e : Fin 3) (n : ℕ) :
    f - cut L w a c e n f hf =
      ∑ v, (f' v - cut L w a c e n (f' v) (h' v)) := by
  ext x
  rw [sum_apply,cut_error]
  simp_rw [cut_error,← Finset.sum_mul]
  rw [he,sum_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end

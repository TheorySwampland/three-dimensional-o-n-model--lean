module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Cesaro
import Mathlib.Analysis.Complex.Circle

/-! A character-twisted compact orbit has an eigenvector in its closed real convex hull. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge

open Set Metric
open Equator.Loop.Time.Light.Symmetry (fixed_on)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def characterHull (D : Subgroup (Motion H)) (χ : D → ℂ) (x : H) : Set H :=
  closure (convexHull ℝ (range fun u : D => conj (χ u) • u.val x))

theorem character_cancel {z : ℂ} (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [Complex.conj_mul']
  simp [hz]

theorem character_vector (D : Subgroup (Motion H))
    (hd : ∀ u v : D, Commute u.val v.val)
    (hcompact : ∀ x : H, IsCompact (closure (range fun u : D => u.val x)))
    (χ : D → ℂ) (hχ : ∀ u, ‖χ u‖ = 1)
    (hχm : ∀ u v, χ (u * v) = χ u * χ v) (x : H) :
    ∃ ξ ∈ characterHull D χ x, ∀ u : D, u.val ξ = χ u • ξ := by
  let A (u : D) : H →L[ℝ] H :=
    ((conj (χ u)) • u.val.toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
  let O := range fun u : D => A u x
  let K := characterHull D χ x
  have hK : K = closure (convexHull ℝ O) := rfl
  have hmul (u v : D) (y : H) : A u (A v y) = A (u * v) y := by
    change conj (χ u) • u.val (conj (χ v) • v.val y) = conj (χ (u * v)) • (u * v).val y
    rw [map_smul,smul_smul,hχm,map_mul]
    rfl
  have hcomp : IsCompact K := by
    let S := (fun p : ℂ × H => p.1 • p.2) ''
      (closedBall 0 1 ×ˢ closure (range fun u : D => u.val x))
    have hS : IsCompact S := ((isCompact_closedBall (0 : ℂ) 1).prod (hcompact x)).image
      (continuous_fst.smul continuous_snd)
    have hOS : O ⊆ S := by
      rintro _ ⟨u,rfl⟩
      refine ⟨(conj (χ u),u.val x), ⟨?_,subset_closure ⟨u,rfl⟩⟩, rfl⟩
      rw [mem_closedBall, dist_zero_right, Complex.norm_conj, hχ]
    rw [hK]
    exact (hS.totallyBounded.subset hOS).convexHull.closure.isCompact_of_isClosed isClosed_closure
  have hconv : Convex ℝ K := by rw [hK]; exact (convex_convexHull ℝ O).closure
  have hnon : K.Nonempty := by
    rw [hK]
    exact ⟨A 1 x, subset_closure (subset_convexHull ℝ O ⟨1,rfl⟩)⟩
  have hmap (u : D) : MapsTo (A u) K K := by
    have hO : MapsTo (A u) O O := by
      rintro _ ⟨v,rfl⟩
      exact ⟨u * v, (hmul u v x).symm⟩
    have hconvO : MapsTo (A u) (convexHull ℝ O) (convexHull ℝ O) := by
      apply mapsTo_iff_image_subset.mpr
      rw [show (A u) '' convexHull ℝ O = convexHull ℝ ((A u) '' O) from
        (A u).toLinearMap.image_convexHull O]
      exact convexHull_mono (mapsTo_iff_image_subset.mp hO)
    simpa only [hK] using hconvO.closure (A u).continuous
  obtain ⟨ξ,hξ,hfix⟩ := fixed_on hcomp hconv hnon A hmap (fun u v y => by
    rw [hmul, hmul, show u * v = v * u from Subtype.ext (hd u v).eq])
  refine ⟨ξ,hξ,fun u => ?_⟩
  have he : conj (χ u) • u.val ξ = ξ := hfix u
  calc
    u.val ξ = (χ u * conj (χ u)) • u.val ξ := by
      rw [mul_comm (χ u),character_cancel (hχ u),one_smul]
    _ = χ u • ξ := by rw [mul_smul,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge
end

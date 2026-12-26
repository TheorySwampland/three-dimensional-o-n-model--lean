module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Auxiliary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Exchange

/-! The local geometry fixes the short dipole independently of the
remote pair. The determinant uses only the first remote endpoint,
while the diagonal and split charges retain the prescribed pair price. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple

open NonGaussian Scaling.Collision Split
open Fusion (Slope)
open Fusion.Estimate.Triple (background determinant)
open Fusion.Estimate.Triple.Layout (member tipped)
open NearLeg.Label (zone)
open NearLeg.Mirror (tip)
open Threshold (axial)

variable {ν : State} {ρ : Slope} {i j M s k : ℕ} {K a b m L : ℝ} {x t u v y z w : Site}

theorem Placed.data (g : Placed i j M (2^k) x u v y z w)
    (hν : IsFreeBoundaryState betaChi ν) (h : Frame ρ ν K i j x t L)
    (hK : 1 ≤ K) (hk : k ≤ i) (hm : NearLeg.width ν ρ.val k ≤ m) :
    Data ν x t u y w (tip (2^k) 0 y) K (mass ν j) (rate ν i) (axial ν (2^k)) m L := by
  have he {q : Site} (hq : q ∈ [w,y]) : q ∈ [w,y,u] := List.mem_append_left [u] hq
  have hi {q : Site} (hq : q ∈ [w,y,u]) := g.inside q (member hq)
  refine ⟨fun q hq => h.lower q (hi (he hq)), ?_, fun q hq => h.diagonal q (hi (he hq)),
    fun q hq r hr => h.both q (hi hq) r (hi hr), ?_,
    fun q hq => NearLeg.Mirror.magnetic hν (g.original.tip_far hq)⟩
  · intro q hq
    apply h.upper
    rw [show [w,y,tip (2^k) 0 y] = [w,y] ++ [tip (2^k) 0 y] from rfl] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hi (he hq)
    rw [List.mem_singleton.mp hq]
    exact g.inside _ tipped
  · intro q hq
    have hs : (2:ℝ)^k ≤ dist (tip (2^k) 0 y) q := by
      simpa only [Dipole.Label.Far, Nat.cast_pow, Nat.cast_two] using g.original.tip_far (he hq)
    exact (h.one q (hi (he hq)) k hk _ hs).trans
      (mul_le_mul_of_nonneg_left hm (mul_nonneg (zero_le_one.trans hK) (mass_pos hν j).le))

theorem background_lower (hν : IsFreeBoundaryState betaChi ν)
    (g : Placed i j M s x u v y z w) (hK : 0 < K) (ha : 0 < a)
    (h : Data ν x t u y w (tip s 0 y) K a b (axial ν s) m L)
    (hdrop : 2 * K^2 * axial ν (M*s) ≤ axial ν s) :
    a * axial ν s / (2*K) ≤ Dipole.corr ν (background x y w (tip s 0 y)) := by
  have hg := g.location.spread y (by simp) w (by simp)
    (by have := g.original.nodup; simp at this; tauto)
  have hp : zone s y (tip s 0 y) := .inr ⟨0,rfl⟩
  have hw : zone s w w := .inl rfl
  have hf := NearLeg.Mirror.magnetic hν (hp.cross hw hg)
  have hu := mul_le_mul hf (h.upper y (by simp))
    (Threshold.twoPoint_nonneg hν _) (Threshold.axial_nonneg hν _)
  have hs : twoPoint ν (tip s 0 y-w) * twoPoint ν (x-y) ≤ a * axial ν s / (2*K) := by
    refine hu.trans ((le_div_iff₀ (by positivity : 0 < 2*K)).mpr ?_)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hdrop ha.le)
  refine le_trans ?_ (determinant hν _ _ _ _)
  rw [NearLeg.Mirror.tip_axial hν]
  refine le_trans ?_ (sub_le_sub
    (mul_le_mul_of_nonneg_right (h.lower w (by simp)) (Threshold.axial_nonneg hν _)) hs)
  field_simp
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Exterior.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Restriction
import Mathlib.Tactic.Ring

/-! # Exterior readings preserve the high-digit estimates on the retained region -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter
open Equator.Plane (Bit block mem_block)

variable {W : Ultrafilter (ℕ × ℕ)} {Y : Ultra.operators Wave.Layer} {i : ℕ}
  {B : Finset UniqueCFT.Entropy.Sweep.Site} {K : ℝ}

theorem rowOutside_smooth (hY : rowOutside W Y i B) (hK : ∀ p, ‖Y.val p‖ ≤ K) :
    ∀ᶠ q : ℕ × ℕ in W, ∀ d (x : Wave.Layer (i, q)) a, Smooth B d (i, q) x a →
      Smooth B d (i, q) (Y.val (i, q) x) (K * a) := by
  filter_upwards [hY] with q hq
  obtain ⟨s, hd, hs, M, hM⟩ := hq
  intro d x a hx
  let T := Y.val (i, q)
  have hT (v : Wave.Layer (i, q)) : ‖T v‖ ≤ K * ‖v‖ :=
    (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _))
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK (i, q))
  refine ⟨(hT x).trans (mul_le_mul_of_nonneg_left hx.1 hK₀), ?_⟩
  intro j hj hjB hjd
  have hjq : j.2 < q.2 := (mem_block.mp hj).2
  have hjs : j ∉ s :=
    fun hm => Finset.disjoint_left.mp hd hm (mem_block.mpr ⟨hjB, hjq⟩)
  have hswap : Commute (swap hj) T := by
    change Commute (swap hj) (Y.val (i, q))
    rw [hM]
    exact swap_commute hj hs hjs M
  have havg : Commute (average hj) T := by
    show average hj * T = T * average hj
    rw [average, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hswap.eq]
  have he : average hj (T x) = T (average hj x) := DFunLike.congr_fun havg.eq x
  change ‖average hj (T x) - T x‖ ≤ _
  rw [he, ← map_sub]
  calc
    _ ≤ K * ‖average hj x - x‖ := hT _
    _ ≤ K * (toll j * a) := mul_le_mul_of_nonneg_left (hx.2 j hj hjB hjd) hK₀
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end

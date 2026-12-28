module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Net
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! A real spacing and one common orthogonal motion. The Palm
intensity does not depend on the orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory
open QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

namespace Frame

def orthogonal (H : ℝ) (hH : 0 < H) (g : SpinGroup 3) : Frame where
  toFun x := H • Grid.turn g x
  invFun x := H⁻¹ • Grid.turn g⁻¹ x
  map_add' x y := by
    have he : Grid.turn g (x+y) = Grid.turn g x + Grid.turn g y :=
      congrArg WithLp.ofLp (map_add g.val (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    rw [he,smul_add]
  map_smul' a x := by
    change H • Grid.turn g (a • x) = a • H • Grid.turn g x
    rw [Grid.turn_smul,smul_comm]
  left_inv x := by
    change H⁻¹ • Grid.turn g⁻¹ (H • Grid.turn g x) = x
    rw [Grid.turn_smul, Grid.turn_inv, inv_smul_smul₀ hH.ne']
  right_inv x := by
    change H • Grid.turn g (H⁻¹ • Grid.turn g⁻¹ x) = x
    rw [Grid.turn_smul, smul_inv_smul₀ hH.ne']
    simpa only [inv_inv] using Grid.turn_inv g⁻¹ x

theorem turn_preserving (g : SpinGroup 3) : MeasurePreserving (Grid.turn g) volume volume :=
  (PiLp.volume_preserving_ofLp (Fin 3)).comp
    ((Unitary.linearIsometryEquiv g).measurePreserving.comp (PiLp.volume_preserving_toLp (Fin 3)))

theorem wide_orthogonal {H : ℝ} (hH : 0 < H) (g : SpinGroup 3) (h : 4 ≤ H) :
    (orthogonal H hH g).Wide := by
  intro x hx
  have hb : ‖x‖ ≤ 1/2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr ?_
    intro i
    obtain ⟨hl,hu⟩ := mem_cell.mp hx i
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by linarith,hu.le⟩
  have ht : ‖H⁻¹ • Grid.turn g⁻¹ x‖ < 1/2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hH).le, inv_mul_lt_iff₀ hH]
    linarith [Grid.turn_le g⁻¹ x]
  apply mem_cell.mpr
  intro i
  have hi := (norm_le_pi_norm _ i).trans_lt ht
  rw [Real.norm_eq_abs,abs_lt] at hi
  change -(1:ℝ)/2 ≤ (H⁻¹ • Grid.turn g⁻¹ x) i ∧ _
  exact ⟨by linarith [hi.1],hi.2⟩

theorem intensity_orthogonal (H : ℝ) (hH : 0 < H) (g : SpinGroup 3) :
    (orthogonal H hH g).intensity = H⁻¹ ^ 3 := by
  let f : Point 2 →ₗ[ℝ] Point 2 := H • LinearMap.id
  have hd : LinearMap.det f = H ^ 3 := by
    simp [f,LinearMap.det_smul]
  have hm : volume.map (orthogonal H hH g) = volume.map f := by
    change volume.map (f ∘ Grid.turn g) = _
    rw [← Measure.map_map f.continuous_on_pi.measurable (turn_preserving g).measurable,
      (turn_preserving g).map_eq]
  rw [map_volume, Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [hd]; positivity),
    hd, abs_of_pos (by positivity), ← inv_pow] at hm
  have he := congrArg (fun m : Measure (Point 2) => m cell) hm
  simp only [smul_apply, volume_cell, smul_eq_mul, mul_one] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (intensity_pos _).le (by positivity)).mp he

/-- The frame of a net with k reports per mesh width. -/
def net (k : ℕ) (ℓ : ℝ) (hk : 0 < k) (hℓ : 0 < ℓ) (g : SpinGroup 3) : Frame :=
  orthogonal (ℓ / k) (by positivity) g

theorem net_intensity (k : ℕ) (ℓ : ℝ) (hk : 0 < k) (hℓ : 0 < ℓ) (g : SpinGroup 3) :
    (net k ℓ hk hℓ g).intensity = (k : ℝ) ^ 3 * ℓ⁻¹ ^ 3 := by
  rw [net, intensity_orthogonal, inv_div, div_eq_mul_inv, mul_pow]

theorem net_wide {k : ℕ} {ℓ : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ) (g : SpinGroup 3)
    (h : 4*k ≤ ℓ) : (net k ℓ hk hℓ g).Wide :=
  wide_orthogonal _ _ ((le_div_iff₀ (by positivity : (0 : ℝ) < k)).mpr h)

theorem position_eq_center {k : ℕ} {ℓ : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ) (g : SpinGroup 3)
    (ω : Point 2) (i j : Site) {x : Site}
    (hx : nearest ((net k ℓ hk hℓ g).position ω i) = x) :
    (net k ℓ hk hℓ g).position ω (i+j) - embed x =
      Grid.Net.center k ℓ ((net k ℓ hk hℓ g).position ω i - embed x) g j := by
  let L := net k ℓ hk hℓ g
  have ho : L.position ω i - embed x ∈ cell := by
    rw [← hx]
    exact phase_mem _
  have ha : L (embed j) = ℓ • Grid.turn g (Grid.Net.relative k j) := by
    change (ℓ / k) • Grid.turn g (embed j) = ℓ • Grid.turn g ((k : ℝ)⁻¹ • embed j)
    rw [Grid.turn_smul, smul_smul, div_eq_mul_inv]
  change L (ω + embed (i+j)) - embed x = offset (L.position ω i - embed x) + _
  rw [map_add embed,← add_assoc, map_add L, ha, offset, Set.indicator_of_mem ho, id_eq]
  unfold position
  abel

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end

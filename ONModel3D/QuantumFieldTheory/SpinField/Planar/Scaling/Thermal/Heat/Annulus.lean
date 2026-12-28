module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Local
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Radial
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.CubicBump

/-! Geometry of the initial two magnetic windows in the local
hierarchy. Once the inner radius is sufficiently large all four
nearest-distance factors are one. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Infrared (Dipole Cubic)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (CubicLabel)

variable {H A : Dipole}

/-- Positive separation and an upper bound on the radii of both
legs and their relative displacement on the closed windows. -/
theorem Separated.annulus (h : Separated A) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧
      ∀ x ∈ tsupport A.1, ∀ y ∈ tsupport A.2, c ≤ dist x y ∧
        radius x ≤ D ∧ radius y ≤ D ∧ radius (x-y) ≤ D := by
  let K := tsupport A.1 ×ˢ tsupport A.2
  have hk : IsCompact K := IsCompact.prod h.first h.second
  let d (u : Kernel.Position) := dist u.1 u.2
  let b (u : Kernel.Position) := max (radius u.1) (max (radius u.2) (radius (u.1 - u.2)))
  have hd : Continuous d := continuous_fst.dist continuous_snd
  have hb : Continuous b := (radius_continuous.comp continuous_fst).max
    ((radius_continuous.comp continuous_snd).max
      (radius_continuous.comp (continuous_fst.sub continuous_snd)))
  by_cases hK : K.Nonempty
  · obtain ⟨u,hu,hlo⟩ := hk.exists_isMinOn hK hd.continuousOn
    obtain ⟨v,_,hhi⟩ := hk.exists_isMaxOn hK hb.continuousOn
    have hn : u.1 ≠ u.2 := fun he => disjoint_left.mp h.apart hu.1 (he.symm ▸ hu.2)
    refine ⟨d u,|b v|+1,dist_pos.mpr hn,by positivity,fun x hx y hy => ?_⟩
    have hm : (x,y) ∈ K := ⟨hx,hy⟩
    have he := (hhi hm).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    rw [show b (x,y) = max (radius x) (max (radius y) (radius (x-y))) by rfl,
      max_le_iff, max_le_iff] at he
    exact ⟨hlo hm, he⟩
  exact ⟨1,1,zero_lt_one,zero_lt_one,fun x hx y hy => (hK ⟨(x,y),hx,hy⟩).elim⟩

private theorem rotate_mem (γ : Cubic) (f : RealTest) {x : Point 2}
    (h : x ∈ tsupport (γ.orbitProbe f)) : γ.pointEquiv x ∈ tsupport f := by
  refine closure_minimal (t := γ.pointEquiv ⁻¹' tsupport f) ?_
    ((isClosed_tsupport _).preimage γ.pointEquiv.continuous) h
  intro y hy
  exact subset_tsupport _ (show f (γ.pointEquiv y) ≠ 0 from hy)

theorem Separated.inner_dist (h : Separated H) :
    ∀ᶠ r : ℝ in atTop, ∀ γ : Cubic, ∀ x ∈ tsupport (H.rotate γ).1,
      ∀ y ∈ tsupport (H.rotate γ).2, 1 ≤ dist (r • x) (r • y) := by
  obtain ⟨c,_,hc,_,hd⟩ := h.annulus
  filter_upwards [eventually_ge_atTop (1/c), eventually_gt_atTop 0] with r hr hp γ x hx y hy
  have hxy := (hd _ (rotate_mem γ H.1 hx) _ (rotate_mem γ H.2 hy)).1
  rw [(OrderedPhase.Rotation.cubic_isometry γ).dist_eq] at hxy
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hp.le, ← dist_eq_norm]
  exact ((div_le_iff₀ hc).mp hr).trans (mul_le_mul_of_nonneg_left hxy hp.le)

theorem inner_radius_bound : ∃ B : ℝ, ∀ x : Point 2, ‖x‖ ≤ 1/16 → radius x ≤ B := by
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0 : Point 2) (1/16)).image radius_continuous).bddAbove
  exact ⟨B, fun x hx => hB (mem_image_of_mem _ (by simpa [Metric.mem_closedBall] using hx))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

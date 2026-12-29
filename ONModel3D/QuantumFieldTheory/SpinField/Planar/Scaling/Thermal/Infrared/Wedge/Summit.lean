module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Inverse

/-! A polynomial bound on a backward sequence controls its highest
visible eigenvalue. The projection of the original vector at that energy
is the strong limit of the rescaled sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge

open Critical QFTInfra.Foundation QFTInfra.CFT Filter Stress
open Stress.Insertion.Radial
open Stress.Multiple.Expansion
open Dose.Sphere.Power (peak peak_eigen)
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ J d p : ℝ} {x y z : Space G Δ}
    {r : ℕ → ℝ} {u : ℕ → Space G Δ}

structure Inverse (G : ScalarStressKernel 2 (Fin 2)) (Δ J p : ℝ) (x : Space G Δ)
    (r : ℕ → ℝ) (u : ℕ → Space G Δ) : Prop where
  unit : ∀ k, UnitRadius (r k)
  zero : Tendsto r atTop (𝓝 0)
  finite : FiniteDimensional ℝ (Band G Δ J)
  band : ∀ k, u k ∈ Band G Δ J
  restore : ∀ k, flow G Δ (r k) (u k) = x
  bound : ∃ C : ℝ, ∀ k, ‖(r k)^p • u k‖ ≤ C

structure Summit (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (x : Space G Δ)
    (r : ℕ → ℝ) (u : ℕ → Space G Δ) (d : ℝ) (y : Space G Δ) : Prop where
  eigen : Eigen G Δ d y
  nonzero : y ≠ 0
  band : x ∈ Band G Δ d
  limit : Tendsto (fun k => (r k)^d • u k) atTop (𝓝 y)

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : Inverse G Δ J p x r u)

include h in
theorem Inverse.ceiling (hs : Summit G Δ x r u d y) : d ≤ p := by
  by_contra! hd
  have he := sub_pos.mpr hd
  obtain ⟨C,hC⟩ := h.bound
  have hl := ((Real.continuousAt_rpow_const 0 _ (Or.inr he.le)).tendsto.comp h.zero).mul_const C
  rw [Real.zero_rpow he.ne',zero_mul] at hl
  apply hs.nonzero
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto' hs.limit.norm hl fun k => ?_
  rw [Function.comp_apply]
  conv_lhs => rw [← sub_add_cancel d p]
  rw [Real.rpow_add (h.unit k).1,
    mul_smul,norm_smul_of_nonneg (Real.rpow_nonneg (h.unit k).1.le _)]
  exact mul_le_mul_of_nonneg_left (hC k) (Real.rpow_nonneg (h.unit k).1.le _)

include hc hb h

theorem Inverse.summit (hx : x ≠ 0) : ∃ d ≤ p, ∃ y, Summit G Δ x r u d y := by
  have hm : x ∈ Band G Δ J :=
    (h.restore 0) ▸ band_invariant hc hb (h.unit 0) J _ (h.band 0)
  let b := modes hc hb h.finite
  obtain ⟨i,hi⟩ := last b hm hx
  have hs : Summit G Δ x r u (b.degree i) (peak b x (b.degree i)) :=
    ⟨peak_eigen b x _,hi.nonzero hc hb h.unit h.zero h.band h.restore,
      hi.band hc hb hm unit_one (flow_one hc hb x),
      hi.limit hc hb h.unit h.zero h.band h.restore⟩
  exact ⟨_,h.ceiling hs,_,hs⟩

theorem Inverse.pair (hs : Summit G Δ x r u d y) (hz : Eigen G Δ d z) :
    ⟪x,z⟫_ℝ = ⟪y,z⟫_ℝ := by
  refine tendsto_nhds_unique tendsto_const_nhds
    ((hs.limit.inner (𝕜 := ℝ) (tendsto_const_nhds (x := z))).congr fun k => ?_)
  rw [← h.restore k,flow_symm hc hb (h.unit k),hz _ (h.unit k),
    real_inner_smul_left,real_inner_smul_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge
end

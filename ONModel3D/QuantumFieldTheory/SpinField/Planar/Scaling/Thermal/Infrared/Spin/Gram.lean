module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin.Action

/-! The displacement Gram inequality applies to a whole backward band.
Only the upper endpoint of the energy interval is used in the diagonal bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin

open QFTInfra.CFT QFTInfra.Foundation Filter Stress Stress.Insertion.Radial
open StressTensor.Unitarity
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t l : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {u v : primaryBand G Δ p}

include hc hb in
theorem lowered_zero (ht : Regular t) (hu : flow G Δ t x = u.val) (i : Fin 3) :
    lowered G Δ ht.radius i x = 0 := by
  apply inner_lift_ext
  intro f
  rw [lowered_adjoint hc hb (transverse_bound hc hb) ht,inner_zero_left]
  change ⟪flow G Δ t x,_⟫_ℝ = _
  rw [hu]
  exact (primary_iff.mp u.property).2 i f

include hc hb in
theorem diagonal (ht : Regular t) (hx : x ∈ Band G Δ p)
    (hu : flow G Δ t x = u.val) (i : Fin 3) :
    ‖raised G Δ ht.radius i x‖^2 ≤ 2*p * ‖u‖^2 := by
  have hh := compression_upper hc hb (transverse_bound hc hb) ht i hx
  rw [lowered_zero hc hb ht hu,norm_zero,zero_pow (by decide),sub_zero,hu] at hh
  exact hh

theorem cross (ht : Regular t) (hx : x ∈ Band G Δ p)
    (hu : flow G Δ t x = u.val) (hv : flow G Δ t y = v.val) (h : i ≠ j) :
    ⟪raised G Δ ht.radius i x,raised G Δ ht.radius j y⟫_ℝ =
      2 * ⟪u,generator hc hb p h v⟫_ℝ := by
  have hh := velocity_compressed (y := y) hc hb (transverse_bound hc hb) ht h hx
  rw [hu,hv,interior_inner,lowered_zero hc hb ht hu,inner_zero_left,sub_zero] at hh
  have hs := skew hc hb h u v
  change ⟪-angularVelocity G Δ i j u.val,v.val⟫_ℝ = _ at hs
  rw [inner_neg_left,neg_inj] at hs
  linarith only [hh,hs]

theorem positive (p : ℝ) : (action hc hb p).Positive p := by
  intro w
  obtain ⟨r,hr⟩ := exists_regular
  obtain ⟨x,hx,hu,_⟩ := band_restore hc hb (primary_iff.mp w.1.property).1 hr.radius
  obtain ⟨y,hy,hv,_⟩ := band_restore hc hb (primary_iff.mp w.2.1.property).1 hr.radius
  obtain ⟨z,hz,hw,_⟩ := band_restore hc hb (primary_iff.mp w.2.2.property).1 hr.radius
  have hn := sq_nonneg ‖raised G Δ hr.radius 0 x + raised G Δ hr.radius 1 y +
    raised G Δ hr.radius 2 z‖
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,
    cross hc hb hr hx hu hv (by decide : (0:Fin 3) ≠ 1),
    cross hc hb hr hx hu hw (by decide : (0:Fin 3) ≠ 2),
    cross hc hb hr hy hv hw (by decide : (1:Fin 3) ≠ 2)] at hn
  rw [Angular.pair_self,Angular.pair_L]
  simp only [action]
  linarith only [hn,diagonal hc hb hr hx hu 0,diagonal hc hb hr hy hv 1,diagonal hc hb hr hz hw 2]

include hc hb in
/-- No nontrivial primary in this band can rotate at frequency l
when its energy is strictly below l+1. -/
theorem primary_zero (hp : p < l + 1) (hl : 1 ≤ l)
    (hx : x ∈ primaryBand G Δ p) (hy : y ∈ primaryBand G Δ p)
    (h₁ : -angularVelocity G Δ 0 1 x = l • y) (h₂ : -angularVelocity G Δ 0 1 y = (-l) • x) :
    x = 0 ∧ y = 0 := by
  have hm : Mode (action hc hb p) l ⟨x,hx⟩ ⟨y,hy⟩ :=
    ⟨Subtype.ext h₁,Subtype.ext h₂⟩
  obtain ⟨hu,hv⟩ := hm.zero (positive hc hb p) hp hl
  exact ⟨congrArg Subtype.val hu,congrArg Subtype.val hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter.Transfer
import UniqueCFT.Conformal.Modular.Inclusion.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The quarter power is continuous in the graph norm. At the middle of the
modular strip the two entries of a Tomita pair are exchanged by conjugation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter

open UniqueCFT.Modular
open Complex Filter Set
open scoped Topology InnerProductSpace Real

open UniqueCFT.Modular.Inclusion
open UniqueCFT.Modular.Logarithm (power power_tendsto power_le power_analytic power_real smooth_top)
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {D : StandardSubspace E} {x y u v : E}

theorem mid_inside : mid ∈ Borchers.interior := by
  change 0 < mid.im ∧ mid.im < π
  rw [mid,mul_I_im,div_ofNat_re,ofReal_re]
  exact ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩

theorem mid_mem : mid ∈ Borchers.strip := Borchers.punctured_le (Borchers.interior_le mid_inside)

/-- The quarter power on a graph vector. -/
@[expose] def atMid (D : StandardSubspace E) (x : E) := power D x mid

theorem mid_add (hx : Graph D x y) (hu : Graph D u v) :
    atMid D (x+u) = atMid D x + atMid D u :=
  tendsto_nhds_unique (power_tendsto (hx.add hu) mid_mem)
    (((power_tendsto hx mid_mem).add (power_tendsto hu mid_mem)).congr fun _ => (map_add _ _ _).symm)

theorem mid_smul (hx : Graph D x y) (c : ℂ) :
    atMid D (c • x) = c • atMid D x :=
  tendsto_nhds_unique (power_tendsto (hx.smul c) mid_mem)
    (((power_tendsto hx mid_mem).const_smul c).congr fun _ => (map_smul _ _ _).symm)

theorem mid_dist (hx : Graph D x y) (hu : Graph D u v) :
    dist (atMid D x) (atMid D u) ≤ dist (x,y) (u,v) := by
  have hi : atMid D (x-u) = atMid D x - atMid D u :=
    tendsto_nhds_unique (power_tendsto (hx.sub hu) mid_mem)
      (((power_tendsto hx mid_mem).sub (power_tendsto hu mid_mem)).congr fun _ => (map_sub _ _ _).symm)
  rw [dist_eq_norm,← hi,Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  exact power_le (hx.sub hu) mid_mem

private theorem exchange_inner (D : StandardSubspace E) (x b : E) :
    ⟪polar D b,x⟫_ℂ = ⟪polar D x,b⟫_ℂ := by
  have hi : ⟪polar D b,polar D (polar D x)⟫_ℂ = ⟪polar D x,b⟫_ℂ := conjugation_inner D b _
  rwa [polar_twice] at hi

private theorem smooth_swap (hx : Graph D x y) (n : ℕ) :
    polar D (smooth D n mid x) = smooth D n mid y := by
  refine ext_inner_right ℂ fun b => ?_
  let f (z : ℂ) := ⟪polar D b,smooth D n z x⟫_ℂ
  let a (z : ℂ) := ⟪b,smooth D n (z+π*I) y⟫_ℂ
  let g (z : ℂ) := conj (a (conj z))
  have hd := smooth_differentiable D n
  have hf : Differentiable ℂ f := (innerSL ℂ _).differentiable.comp (hd.clm_apply (differentiable_const _))
  have ha : Differentiable ℂ a := (innerSL ℂ _).differentiable.comp
    ((hd.comp (differentiable_id.add_const _)).clm_apply (differentiable_const _))
  have hg : Differentiable ℂ g := fun z => by
    simpa only [Function.comp_def,conj_conj,g] using! (ha (conj z)).conj_conj
  have he (t : ℝ) : f t = g t := by
    unfold f g a
    rw [conj_ofReal,smooth_top hx.swap,smooth_real,inner_conj_symm,exchange_inner]
  have hi := strip_unique_interior hf.differentiableOn hf.continuous.continuousOn
    hg.differentiableOn hg.continuous.continuousOn he mid_inside
  have hv : conj mid + π * I = mid := by
    unfold mid
    rw [map_mul,map_div₀,conj_ofReal,map_ofNat,conj_I]
    ring
  unfold f g a at hi
  rwa [hv,inner_conj_symm,exchange_inner] at hi

theorem mid_swap (hx : Graph D x y) : polar D (atMid D x) = atMid D y :=
  tendsto_nhds_unique (((polar D).continuous.tendsto _).comp (power_tendsto hx mid_mem))
    ((power_tendsto hx.swap mid_mem).congr fun n => (smooth_swap hx n).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter
end

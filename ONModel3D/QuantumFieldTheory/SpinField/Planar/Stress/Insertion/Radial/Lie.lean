module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.GeneratorTurn

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Lie brackets on the primary subspace, checked by differentiating in
finite configuration space. The symmetric second derivative cancels. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

variable {a b : Fin 3} {n : ℕ} {z : Config 2 n}

theorem angular_add (i j : Fin 3) (z v : Config 2 n) (t : ℝ) :
    Radial.angular (z + t • v) i j =
      Radial.angular z i j + t • Radial.angular v i j := by
  funext k
  simp only [Radial.angular,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  module

theorem angular_deriv (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hz : Good z) (v : Config 2 n) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => M G Δ l (z + t • v) i j)
      (fderiv ℝ (fderiv ℝ (state G Δ l)) z v (Radial.angular z i j) +
        fderiv ℝ (state G Δ l) z (Radial.angular v i j)) 0 := by
  have hd := (hessian hc l hz v).clm_apply
    (ray_deriv (Radial.angular z i j) (Radial.angular v i j))
  simp only [zero_smul,add_zero] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    dsimp only [M]
    rw [angular_add])

theorem J_two (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : i ≠ j) (h' : a ≠ b) (u : Primary G Δ d) (l : Fin n → Fin 2)
    (hz : Good z) :
    ⟪(J hc hb d h (J hc hb d h' u)).val,state G Δ l z⟫_ℝ =
      ⟪u.val, fderiv ℝ (fderiv ℝ (state G Δ l)) z (Radial.angular z i j)
        (Radial.angular z a b) +
        fderiv ℝ (state G Δ l) z (Radial.angular (Radial.angular z i j) a b)⟫_ℝ := by
  rw [J_state hc hb h _ l hz]
  let v := Radial.angular z i j
  have h₁ := (hasDerivAt_const (0:ℝ) (J hc hb d h' u).val).inner ℝ
    (through (state_deriv hc l hz).differentiableAt v)
  have h₂ := (hasDerivAt_const (0:ℝ) u.val).inner ℝ (angular_deriv hc l hz v a b)
  rw [inner_zero_left,add_zero] at h₁ h₂
  have ht : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    simpa using (ray_deriv z v).continuousAt.tendsto
  refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually hz.eventually] with t hu
  exact J_state hc hb h' u l hu

theorem J_lie (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : i ≠ j) (h' : a ≠ b) {k m : Fin 3} (h'' : k ≠ m)
    (he : ∀ {N : ℕ} (v : Config 2 N),
      Radial.angular (Radial.angular v i j) a b -
      Radial.angular (Radial.angular v a b) i j = Radial.angular v k m)
    (u : Primary G Δ d) :
    J hc hb d h (J hc hb d h' u) - J hc hb d h' (J hc hb d h u) = J hc hb d h'' u := by
  apply Subtype.ext
  apply inner_vector_ext
  intro w
  have hs := (state_smooth hc w.label w.good).isSymmSndFDerivAt (by simp)
  rw [Submodule.coe_sub, inner_sub_left,vector_eq_state,
    J_two hc hb h h' u w.label w.good,J_two hc hb h' h u w.label w.good,
    J_state hc hb h'' u w.label w.good,
    hs (Radial.angular w.point i j) (Radial.angular w.point a b),
    ← inner_sub_right, add_sub_add_left_eq_sub, ← map_sub, he]
  rfl

theorem J_XY (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (u : Primary G Δ d) :
    J hc hb d (by decide : (0 : Fin 3) ≠ 1) (J hc hb d (by decide : (0 : Fin 3) ≠ 2) u) -
    J hc hb d (by decide : (0 : Fin 3) ≠ 2) (J hc hb d (by decide : (0 : Fin 3) ≠ 1) u) =
    J hc hb d (by decide : (1 : Fin 3) ≠ 2) u := by
  apply J_lie
  intro N v
  funext k t
  fin_cases t <;> norm_num [Radial.angular,axis,Pi.single_apply]

theorem J_YZ (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (u : Primary G Δ d) :
    J hc hb d (by decide : (0 : Fin 3) ≠ 2) (J hc hb d (by decide : (1 : Fin 3) ≠ 2) u) -
    J hc hb d (by decide : (1 : Fin 3) ≠ 2) (J hc hb d (by decide : (0 : Fin 3) ≠ 2) u) =
    J hc hb d (by decide : (0 : Fin 3) ≠ 1) u := by
  apply J_lie
  intro N v
  funext k t
  fin_cases t <;> norm_num [Radial.angular,axis,Pi.single_apply]

theorem J_ZX (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (u : Primary G Δ d) :
    J hc hb d (by decide : (1 : Fin 3) ≠ 2) (J hc hb d (by decide : (0 : Fin 3) ≠ 1) u) -
    J hc hb d (by decide : (0 : Fin 3) ≠ 1) (J hc hb d (by decide : (1 : Fin 3) ≠ 2) u) =
    J hc hb d (by decide : (0 : Fin 3) ≠ 2) u := by
  apply J_lie
  intro N v
  funext k t
  fin_cases t <;> norm_num [Radial.angular,axis,Pi.single_apply]

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

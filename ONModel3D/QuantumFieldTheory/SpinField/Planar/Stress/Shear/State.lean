module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Isotropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Smooth
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! A normalized two-leg radial state at a variable direction and
width. Its inner product is exactly the magnetic shell kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace Shear

open Insertion.Radial (Space Good state state_smooth inner_state spin conformal_spin)
open Angle (Regular Isotropic Antipodal)

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ r : ℝ}

/-- The points of a diameter in the punctured unit ball. -/
def endpoints (r : ℝ) (x : Point 2) : Config 2 2 := ![r • x, -(r • x)]

theorem endpoints_good (hr : 0 < r) (hr' : r < 1) (x : Point 2) (hx : radius x = 1) :
    Good (endpoints r x) :=
  (diameter hr hr' ⟨x, hx⟩ 0).good

theorem endpoints_smooth : ContDiff ℝ ∞ (Function.uncurry endpoints) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [Function.uncurry, endpoints] <;> fun_prop

def shellState (G : ScalarStressKernel 2 (Fin 2)) (Δ r : ℝ) (x : Point 2) : Space G Δ :=
  ∑ i : Fin 2, r ^ (2 * Δ) • state G Δ ![i, i] (endpoints r x)

theorem shellState_smooth (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) (x : Point 2) (hx : radius x = 1) :
    ContDiffAt ℝ ∞ (Function.uncurry (shellState G Δ)) (r, x) := by
  unfold Function.uncurry shellState
  refine ContDiffAt.sum fun i _ => ?_
  have hp : ContDiffAt ℝ ∞ (fun p : ℝ × Point 2 => p.1 ^ (2 * Δ)) (r, x) :=
    contDiffAt_fst.rpow_const_of_ne hr.ne'
  have hs : ContDiffAt ℝ ∞ (state G Δ ![i, i]) (Function.uncurry endpoints (r, x)) :=
    state_smooth hc ![i, i] (endpoints_good hr hr' x hx)
  have hq := hs.comp (r, x) (f := Function.uncurry endpoints) endpoints_smooth.contDiffAt
  exact hp.smul hq

theorem shellState_regular (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) : Regular (shellState G Δ r) := by
  intro x hx
  exact (shellState_smooth hc hr hr' x hx).comp x
    (contDiffAt_const.prodMk (contDiffAt_id (𝕜 := ℝ)))

theorem shellState_inner (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4),
      Function.Injective x → G 4 (.inl ∘ l) x = K 4 l x)
    (hr : 0 < r) (hr' : r < 1) (u v : Direction) :
    ⟪shellState G Δ r u.val, shellState G Δ r v.val⟫ = shellPair K r u.val v.val := by
  rw [shellState, shellState, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, shellPair]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inner_state hc ![i, i] (endpoints_good hr hr' u.val u.property)
    ![j, j] (endpoints_good hr hr' v.val v.property)]
  exact scaled_pairing (Δ := Δ) hm hr hr' u v i j

theorem shellState_isotropic (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) : Isotropic (shellState G Δ r) := by
  intro Q hQ x y hx hy
  have he : ∀ (u v : Direction),
      ⟪shellState G Δ r u.val, shellState G Δ r v.val⟫ = shellPair (spin G) r u.val v.val :=
    shellState_inner hc (fun _ _ _ => rfl) hr hr'
  rw [he ⟨_, (radius_mulVec hQ x).trans hx⟩ ⟨_, (radius_mulVec hQ y).trans hy⟩,
    he ⟨x, hx⟩ ⟨y, hy⟩]
  unfold shellPair
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have ht := (conformal_spin hc 4 ![i, i, j, j] _
    (shell_distinct hr hr' ⟨x, hx⟩ ⟨y, hy⟩)).1 Q 0 1 hQ one_pos
  have hm : (fun k => (1 : ℝ) • Q.mulVec (![r⁻¹ • x, -(r⁻¹ • x), r • y, -(r • y)] k) + 0) =
      ![r⁻¹ • Q.mulVec x, -(r⁻¹ • Q.mulVec x), r • Q.mulVec y, -(r • Q.mulVec y)] := by
    funext k
    fin_cases k <;> simp [mulVec_smul, mulVec_neg]
  rw [hm, Real.one_rpow, one_mul] at ht
  exact ht

theorem shellState_antipodal (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) : Antipodal (shellState G Δ r) := by
  intro x hx
  have hx' := (radius_neg x).trans hx
  have he (y : Point 2) (hy : radius y = 1) :
      ⟪shellState G Δ r (-x), shellState G Δ r y⟫ =
      ⟪shellState G Δ r x, shellState G Δ r y⟫ := by
    have hk : ∀ (u v : Direction),
        ⟪shellState G Δ r u.val, shellState G Δ r v.val⟫ = shellPair (spin G) r u.val v.val :=
      shellState_inner hc (fun _ _ _ => rfl) hr hr'
    rw [hk ⟨-x, hx'⟩ ⟨y, hy⟩, hk ⟨x, hx⟩ ⟨y, hy⟩]
    unfold shellPair
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    have hl : ![i, i, j, j] ∘ σ = ![i, i, j, j] := by
      funext k
      fin_cases k <;> norm_num [σ, Equiv.swap_apply_def]
    have hp : ![r⁻¹ • x, -(r⁻¹ • x), r • y, -(r • y)] ∘ σ =
        ![r⁻¹ • (-x), -(r⁻¹ • (-x)), r • y, -(r • y)] := by
      funext k
      fin_cases k <;> norm_num [σ, Equiv.swap_apply_def]
    have h := Insertion.Radial.reindex hc ![i, i, j, j]
      (shell_distinct hr hr' ⟨x, hx⟩ ⟨y, hy⟩) σ
    rw [hl, hp] at h
    exact h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← real_inner_self_eq_norm_sq, inner_sub_right, inner_sub_left, inner_sub_left,
    he _ hx', he _ hx, sub_self, sub_self, sub_self]

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

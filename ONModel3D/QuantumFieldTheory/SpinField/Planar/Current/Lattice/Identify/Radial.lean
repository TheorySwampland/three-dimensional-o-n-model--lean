module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Dilation

/-!
# Small antisymmetric pairs when the spin-one square vanishes

The pair need not be centered. Its norm at width t is a scalar product
at width t², where the center can be moved by a translation of the
exterior word. Cauchy's inequality leaves the centered pair.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical QFTInfra.Foundation QFTInfra.CFT Stress
open Critical.Interaction hiding radius
open Filter Stress.Geometry
open Stress.Insertion.Radial
open Stress.Shear (endpoints)
open Current.SpinOne (labels sign shell)
open scoped Topology RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r : ℝ} {x y : Config 2 2}

/-- The antisymmetric combination of the two color orders at two points. -/
def wedge (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (y : Config 2 2) : Space G Δ :=
  ∑ i : Fin 2, sign i • state G Δ (labels i) y

theorem wedge_continuousAt (hc : G.IsConformal (fun _ => Δ)) (hy : Good y) :
    ContinuousAt (wedge G Δ) y :=
  tendsto_finsetSum _ fun i _ => tendsto_const_nhds.smul (state_smooth hc (labels i) hy).continuousAt.tendsto

theorem shell_wedge (G : ScalarStressKernel 2 (Fin 2)) (Δ r : ℝ) (n : Point 2) :
    shell G Δ r n = r ^ (2 * Δ) • wedge G Δ (endpoints r n) := by
  simp only [shell, wedge, Finset.smul_sum, smul_smul, mul_comm]

theorem wedge_shrink (hc : G.IsConformal (fun _ => Δ)) (hx : Good x) (hy : Good y)
    (hr : 0 < r) (hr' : r ≤ 1) :
    ⟪wedge G Δ (r • x), wedge G Δ y⟫ = ⟪wedge G Δ x, wedge G Δ (r • y)⟫ := by
  simp only [wedge, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_shrink hc _ hx _ hy hr hr']

/-- The exterior word after a translation, read again in the ball. -/
def moved (x : Config 2 2) (v : Point 2) : Config 2 2 :=
  fun i => inversion (inversion (x i) - v)

theorem moved_limit (hx : Good x) {X : ℕ → Config 2 2} {v : ℕ → Point 2}
    (hX : Tendsto X atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun k => moved (X k) (v k)) atTop (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have h₁ := (inv_continuousAt (hx.2.1 i)).tendsto.comp (tendsto_pi_nhds.mp hX i)
  have h₂ := h₁.sub hv
  rw [sub_zero] at h₂
  have h₃ := (inv_continuousAt (inv_ne (hx.2.1 i))).tendsto.comp h₂
  rwa [inv_twice] at h₃

theorem wedge_move (hc : G.IsConformal (fun _ => Δ)) (hx : Good x) (hy : Good y)
    {v : Point 2} (hx' : Good (moved x v)) (hy' : Good (fun i => y i - v)) :
    ⟪wedge G Δ x, wedge G Δ y⟫ = (size Δ x)⁻¹ * size Δ (moved x v) *
      ⟪wedge G Δ (moved x v), wedge G Δ (fun i => y i - v)⟫ := by
  have h (l q : Fin 2 → Fin 2) : ⟪state G Δ l x, state G Δ q y⟫ =
      (size Δ x)⁻¹ * size Δ (moved x v) *
        ⟪state G Δ l (moved x v), state G Δ q (fun i => y i - v)⟫ := by
    rw [inner_raw hc l hx q hy, inner_raw hc l hx' q hy', mul_assoc,
      mul_inv_cancel_left₀ (size_pos Δ hx').ne']
    congr 1
    have hd : Function.Injective (Fin.append (inversion ∘ x) y) :=
      (hx.word l).joint_distinct (hy.word q)
    rw [← shift_spin hc (Fin.append l q) hd (-v)]
    congr 1
    funext i
    cases i using Fin.addCases with
    | left i => simp only [Fin.append_left, Function.comp_apply, moved, inv_twice, sub_eq_add_neg]
    | right i => simp only [Fin.append_right, sub_eq_add_neg]
  simp only [wedge, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end

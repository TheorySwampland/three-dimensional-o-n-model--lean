module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Span
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A conserved traceless primary stress whose constant charges move the
marks satisfies the local law of every conformal Killing field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical MeasureTheory Filter QFTInfra.CFT QFTInfra.Foundation Matrix
open Critical.Interaction (Kernel)
open Stress hiding reflection
open Stress.WardFlux
open Stress.WardFlux.Single
open Stress.Geometry (radius_sq)
open scoped Topology ContDiff

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {n : ℕ} {l : Fin n → Fin 2}
    {y : Config 2 n} {i : Fin n} {V : Point 2 → Point 2}

/-- The diagonal point used as a remote centre. -/
def corner (r : ℝ) : Point 2 := fun _ => r

private theorem bent_apply (a : Fin 3) (z : Point 2) (d : Fin 3) :
    bent a z d = (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) * axis a d - 2 * z a * z d := by
  have h : radius z ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    rw [radius_sq]
    change (∑ i : Fin 3, z i * z i) = _
    rw [Fin.sum_univ_three]
    ring
  change -(2 * z a * z d - radius z ^ 2 * axis a d) = _
  rw [h]
  ring

private theorem rotate_apply (a b : Fin 3) (z : Point 2) (d : Fin 3) :
    rotateField a b z d = z a * axis b d - z b * axis a d := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    simp [rotateField,Motion.J,Matrix.mulVec,dotProduct,axis,Matrix.single]

theorem dilation_span (r : ℝ) : (id : Point 2 → Point 2) =
    ((-1/2 : ℝ) • fun z => bent 0 (z + (corner r + axis 0))) +
      (((1/2 : ℝ) • fun z => bent 0 (z + corner r)) + fun _ => (-1/2 : ℝ) • axis 0 - corner r) := by
  funext z d
  change z d = -1/2 * bent 0 (z + (corner r + axis 0)) d + (1/2 * bent 0 (z + corner r) d +
    (-1/2 * axis 0 d - r))
  rw [bent_apply,bent_apply]
  fin_cases d <;> simp [axis,corner] <;> ring

theorem rotation_span (r : ℝ) {a b : Fin 3} (h : a ≠ b) : rotateField a b =
    ((1/2 : ℝ) • fun z => bent b (z + (corner r + axis a))) +
      (((-1/2 : ℝ) • fun z => bent b (z + corner r)) +
        fun _ => (-1/2 : ℝ) • axis b - r • axis b + r • axis a) := by
  funext z d
  change rotateField a b z d = 1/2 * bent b (z + (corner r + axis a)) d + (-1/2 * bent b (z + corner r) d +
    (-1/2 * axis b d - r * axis b d + r * axis a d))
  rw [bent_apply,bent_apply,rotate_apply]
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | (fin_cases d <;> simp [axis,corner] <;> ring)

theorem special_span (r : ℝ) (j : Fin 3) : (fun z => specialField z j) =
    ((-1 : ℝ) • fun z => bent j (z + corner r)) + (((2*r) • rotateField 0 j) + (((2*r) • rotateField 1 j) +
      (((2*r) • rotateField 2 j) + (((-(2*r)) • id) +
        fun _ => (3*r^2) • axis j - (2*r) • corner r)))) := by
  funext z d
  change specialField z j d = -1 * bent j (z + corner r) d + (2*r * rotateField 0 j z d +
    (2*r * rotateField 1 j z d + (2*r * rotateField 2 j z d + (-(2*r) * z d +
      (3*r^2 * axis j d - 2*r * r)))))
  have hs : specialField z j d = -bent j z d := (neg_neg (specialField z j d)).symm
  rw [hs]
  simp only [bent_apply,rotate_apply]
  fin_cases j <;> fin_cases d <;> simp [axis,corner] <;> ring

/-- Every conformal Killing field moves an isolated mark. -/
theorem fits (hg : Fields G) (hp : G.IsPrimary (fun _ => Δ)) (hK : Scalar K Δ) (h : Moved G K)
    (hy : Function.Injective y) (hV : ContDiff ℝ ∞ V) (hk : Killing V) : Fits G K Δ l y i V := by
  obtain ⟨r,hr⟩ : ∃ r : ℝ, ∀ j, 0 < y j 0 + r := by
    refine ⟨1 + ∑ j, |y j 0|,fun j => ?_⟩
    have h₁ := Finset.single_le_sum (f := fun j => |y j 0|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    have h₂ := neg_abs_le (y j 0)
    linarith
  have hc (b : Point 2) (hb : ∀ j, 0 < y j 0 + b 0) (a : Fin 3) :
      Fits G K Δ l y i (fun z => bent a (z + b)) := by
    refine Fits.shifted hp hK hy b (Fits.centre hg hp hK h (fun j k hjk => hy (add_right_cancel hjk))
      (fun j h₀ => (hb j).ne' ?_) a)
    exact congrFun h₀ 0
  have h₀ := hc (corner r) hr
  have h₁ (c : Fin 3) := hc (corner r + axis c) fun j => by
    have h₂ : 0 ≤ (axis c : Point 2) 0 := by
      rw [axis,Pi.single_apply]
      split_ifs <;> norm_num
    change 0 < y j 0 + (r + (axis c : Point 2) 0)
    linarith [hr j]
  have hconst (c : Point 2) : Fits G K Δ l y i (fun _ => c) := Fits.const hg h hy c
  have hid : Fits G K Δ l y i id := by
    rw [dilation_span r]
    exact ((h₁ 0 0).smul _).add hg hy (((h₀ 0).smul _).add hg hy (hconst _))
  have hrot (a b : Fin 3) : Fits G K Δ l y i (rotateField a b) := by
    by_cases hab : a = b
    · subst hab
      have he : rotateField a a = fun _ => (0 : Point 2) := by
        funext z d
        rw [rotate_apply,sub_self]
        rfl
      rw [he]
      exact hconst 0
    rw [rotation_span r hab]
    exact ((h₁ a b).smul _).add hg hy (((h₀ b).smul _).add hg hy (hconst _))
  refine Killing.induction hk hV (fun V => Fits G K Δ l y i V) (fun U V hU hV => hU.add hg hy hV)
    (fun r U hU => hU.smul r) hconst hid hrot fun j => ?_
  rw [special_span r j]
  exact ((h₀ j).smul _).add hg hy (((hrot 0 j).smul _).add hg hy (((hrot 1 j).smul _).add hg hy
    (((hrot 2 j).smul _).add hg hy ((hid.smul _).add hg hy (hconst _)))))

/-- The local law of the whole conformal algebra. -/
theorem localLaw_of_moved (hg : Fields G) (hp : G.IsPrimary (fun _ => Δ)) (hK : Scalar K Δ)
    (h : Moved G K) : LocalLaw G K Δ := by
  intro m l y V g c hy hV hk hs hc he
  obtain ⟨j,hj⟩ := (apart_at hy).exists
  rw [hg.bundle l hy hV hk hs hc he (apart_bell hj)]
  exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·)
    ((fits hg hp hK h hy hV hk).law _ (apart_bell hj i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end

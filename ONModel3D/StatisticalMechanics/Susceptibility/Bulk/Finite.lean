module

public import ONModel3D.StatisticalMechanics.Susceptibility.Response.Shift
public import ONModel3D.StatisticalMechanics.Susceptibility.Mass.Limit

/-! On the torus with constant field h, the magnetization is h times the
row sum of the transverse kernel. The triangular angular test controls the
second moment of one coordinate in terms of the three response costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bulk

open PhaseDiagram.Threshold (Side Cube project)
open Stiffness.Slab (torusKernel)
open Response (volume axisMoment form near far)

variable {N : ℕ+} {β B h : ℝ} {i j k : Fin N} {L : Side} {n : ℕ}

theorem plain_bound {K : Cube L → ℝ} {T : Cube L → Cube L → ℝ} {s : ℝ}
    (ht : ∀ x y, T x y = K (y-x)) (hk : 0 ≤ K)
    (hu : form (fun _ => h) Profile.plain T ≤
      B * ((n : ℝ)^2 * volume L * (h * (h*s)) + (h*s)^2 * near n T + far n T)) :
    h^2 * axisMoment K ≤ 72*B * ((n : ℝ)^2 * (h^2*s) +
      (h*s)^2 * Response.J n K + Response.tailSq n K) := by
  have he : (fun _ : ZMod L.val => h) = h • (1 : ZMod L.val → ℝ) := by
    funext x
    simp
  rw [he, Response.form_smul, Response.near_shift ht, Response.far_shift ht] at hu
  apply le_of_mul_le_mul_left _ (Response.volume_pos L)
  calc
    _ = h^2 * (volume L * axisMoment K) := by ring
    _ ≤ h^2 * (72 * form 1 Profile.plain T) :=
      mul_le_mul_of_nonneg_left (Response.plain_lower ht hk) (sq_nonneg _)
    _ = 72 * (h^2 * form 1 Profile.plain T) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 72)).trans_eq (by ring)

/-- Finite-volume version of the homogeneous estimate in response/slice (6),
with h² left on the moment side. -/
theorem finite (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hβ : 0 < β)
    (hg : Response.Good N β B) (hh : 0 < h) (hh' : h ≤ 1) (hn : 2 ≤ n) (hL : 2*n ≤ L.val) :
    h^2 * axisMoment (torusKernel i j β h (project L)) ≤
      72*B * ((n : ℝ)^2 * (h^2 * Mass.periodic i j β L h) +
        (h * Mass.periodic i j β L h)^2 * Response.J n (torusKernel i j β h (project L)) +
        Response.tailSq n (torusKernel i j β h (project L))) := by
  let G := Torus.homogeneous i j k hij hik hjk hβ
  let s := Mass.periodic i j β L h
  have hk : 0 ≤ torusKernel i j β h (project L) := fun z => Kernel.torus_nonneg hij hβ.le z
  have hs : 0 ≤ s := Finset.sum_nonneg fun z _ => hk z
  have hm (x : Cube L) : (Torus.frame G L).m (fun _ => h) x = h*s :=
    Torus.homogeneous_m hij hik hjk hβ h x
  refine plain_bound (Torus.homogeneous_T hij hik hjk hβ h) hk ?_
  exact hg G L (f := fun _ => h) (H := Finset.univ) (H' := Finset.univ)
    (M := h*s) (U := h * (h*s)) (fun _ => ⟨hh.le, hh'⟩) hn hL
    (Profile.plain_slope L) (fun _ _ _ _ => Finset.mem_univ _)
    (fun _ _ _ _ => Finset.mem_univ _) (fun x _ => (hm x).le)
    (fun x _ => (congrArg (h * ·) (hm x)).le) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bulk
end

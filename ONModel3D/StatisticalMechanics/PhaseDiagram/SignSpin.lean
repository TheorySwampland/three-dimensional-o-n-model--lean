module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.SignOrder
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Resolve a spin into its orthogonal projection and the signed height
above a hyperplane. The two possible spins have their usual Ising order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Sign

variable {N : ℕ+}

def mirror (u : Spin N) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
  (ℝ ∙ u.val)ᗮ.reflection

def height (u s : Spin N) : ℝ := ⟪u.val,s.val⟫_ℝ

def foot (u s : Spin N) : SpinSpace N := s.val - height u s • u.val

theorem height_mirror (u s : Spin N) :
    height u (rotateSpin (mirror u) s) = -height u s := by
  change ⟪u.val,mirror u s.val⟫_ℝ = -⟪u.val,s.val⟫_ℝ
  rw [real_inner_comm,(mirror u).inner_map_eq_flip,mirror,Submodule.reflection_symm,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg,inner_neg_right,real_inner_comm]

theorem mirror_apply (u s : Spin N) :
    mirror u s.val = s.val - (2 * height u s) • u.val := by
  rw [mirror,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
    norm_eq_of_mem_sphere,RCLike.ofReal_one,one_pow,div_one,neg_sub,two_nsmul,
    two_mul,add_smul]
  rfl

theorem foot_mirror (u s : Spin N) :
    foot u (rotateSpin (mirror u) s) = foot u s := by
  rw [foot,height_mirror,neg_smul,sub_neg_eq_add]
  change mirror u s.val + _ = _
  rw [mirror_apply,two_mul,add_smul,foot]
  abel

theorem mirror_twice (u s : Spin N) :
    rotateSpin (mirror u) (rotateSpin (mirror u) s) = s :=
  Subtype.ext (Submodule.reflection_reflection _ _)

theorem inner_split (u s t : Spin N) :
    ⟪s.val,t.val⟫_ℝ = ⟪foot u s,foot u t⟫_ℝ + height u s * height u t := by
  rw [foot,foot,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere,one_pow,real_inner_comm u.val s.val]
  unfold height
  ring

theorem dist_of_same_foot {u s t : Spin N} (he : foot u s = foot u t)
    (hle : height u s ≤ height u t) : dist s t = height u t - height u s := by
  have hs : t.val - s.val = (height u t - height u s) • u.val := by
    rw [sub_smul]
    unfold foot at he
    calc
      _ = (t.val - height u t • u.val) - (s.val - height u s • u.val) +
        (height u t • u.val - height u s • u.val) := by abel
      _ = _ := by rw [he,sub_self,zero_add]
  rw [Subtype.dist_eq,dist_comm,dist_eq_norm,hs,norm_smul,norm_eq_of_mem_sphere,mul_one,
    Real.norm_of_nonneg (sub_nonneg.mpr hle)]

def flip (u : Spin N) (b : Bool) (s : Spin N) : Spin N :=
  if b then s else rotateSpin (mirror u) s

theorem flip_not (u s : Spin N) (b : Bool) :
    flip u (!b) s = rotateSpin (mirror u) (flip u b s) := by
  cases b <;> simp [flip,mirror_twice]

theorem foot_flip (u s : Spin N) (b : Bool) : foot u (flip u b s) = foot u s := by
  cases b <;> simp [flip,foot_mirror]

theorem height_flip_mono {u s : Spin N} (h : 0 ≤ height u s) :
    Monotone fun b => height u (flip u b s) := by
  rintro (_|_) (_|_) hle
  · exact le_rfl
  · simpa [flip,height_mirror] using neg_le_self h
  · exact ((by decide : ¬ true ≤ false) hle).elim
  · exact le_rfl

def upper (u s : Spin N) : Spin N := flip u (decide (0 ≤ height u s)) s

theorem height_upper (u s : Spin N) : 0 ≤ height u (upper u s) := by
  by_cases h : 0 ≤ height u s
  · simp [upper,flip,h]
  · simpa [upper,flip,h,height_mirror] using (le_of_not_ge h)

end Sign

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end

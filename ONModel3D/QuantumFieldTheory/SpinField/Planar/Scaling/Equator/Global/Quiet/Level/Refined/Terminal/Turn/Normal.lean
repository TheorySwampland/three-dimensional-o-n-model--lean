module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Carry the second normal through a move of the first frame.
Its two coordinates in the tangent plane determine the score
without any condition on the second frame's handedness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Turn

open Real Set Biarc
open scoped RealInnerProductSpace

variable {f k j : Frame} {a b A h₀ h L : ℝ}

def cosine (f k : Frame) := ⟪k.normal,f.normal⟫
def sine (f k : Frame) := ⟪k.normal,f.tangent⟫

theorem unit (hk : k.base = f.base) : cosine f k^2 + sine f k^2 = 1 := by
  have ht := f.coordinates k.normal
  have hb : ⟪f.base,k.normal⟫ = 0 := by rw [← hk,k.bn]
  rw [hb,real_inner_comm k.normal f.normal,real_inner_comm k.normal f.tangent,
    k.nn,zero_pow (by decide : 2 ≠ 0),zero_add] at ht
  exact ht

def place (hk : k.base = f.base) (j : Frame) : Frame where
  base := j.base
  normal := cosine f k • j.normal + sine f k • j.tangent
  hand := j.hand
  bb := j.bb
  nn := by
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      j.nn,j.tt,j.nt,j.tn]
    linarith only [unit hk]
  bn := by simp only [inner_add_right,real_inner_smul_right,j.bn,j.bt,mul_zero,zero_add]
  hh := j.hh

theorem normal_dot (hk : k.base = f.base) (j : Frame) :
    ⟪(place hk j).normal,j.normal⟫ = cosine f k := by
  simp only [place,inner_add_left,real_inner_smul_left,j.nn,j.tn,mul_one,mul_zero,add_zero]

theorem tangent_dot (hk : k.base = f.base) (j : Frame) :
    ⟪(place hk j).normal,j.tangent⟫ = sine f k := by
  simp only [place,inner_add_left,real_inner_smul_left,j.nt,j.tt,mul_zero,mul_one,zero_add]

theorem distance (hk : k.base = f.base) (j : Frame) :
    ‖(place hk j).normal-j.normal‖ = ‖k.normal-f.normal‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_sq_real,norm_sub_sq_real,
    (place hk j).norm_normal,j.norm_normal,k.norm_normal,f.norm_normal,normal_dot,cosine]

theorem same_normal (hk : k.base = f.base) (j : Frame) (he : k.normal = f.normal) :
    place hk j = j := by
  refine Frame.ext rfl ?_ rfl
  have hd := distance hk j
  rw [he,sub_self,norm_zero] at hd
  exact sub_eq_zero.mp (norm_eq_zero.mp hd)

theorem normal_coeff (hk : k.base = f.base) (y : Space) :
    ⟪k.normal,y⟫ = cosine f k*⟪f.normal,y⟫+sine f k*⟪f.tangent,y⟫ := by
  have hi := f.coordinates k.normal
  have hf := f.coordinates y
  have hj := f.coordinates (k.normal+y)
  have hb : ⟪f.base,k.normal⟫ = 0 := by rw [← hk,k.bn]
  simp only [inner_add_left,inner_add_right,hb,real_inner_comm k.normal f.normal,
    real_inner_comm k.normal f.tangent,real_inner_comm k.normal y] at hj hi
  unfold cosine sine
  linarith only [hj,hi,hf]

theorem flat (hk : k.base = f.base) (he : sine f k = 0) (hd : ‖k.normal-f.normal‖ ≤ 1) :
    k.normal = f.normal := by
  have ht := unit hk
  rw [he,zero_pow (by decide : 2 ≠ 0),add_zero] at ht
  have hh := norm_sub_sq_real k.normal f.normal
  rw [k.norm_normal,f.norm_normal,← cosine] at hh
  rcases sq_eq_one_iff.mp ht with h|h
  · apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply (sq_eq_zero_iff.mp)
    linarith only [h,hh]
  linarith only [h,hh,pow_le_pow_left₀ (norm_nonneg _) hd 2]

theorem data (hk : Bend f k a b A h₀) (hc : A*h₀ ≤ h/10^8)
    (ha : |a| ∈ Icc (1/2:ℝ) 10) (hb : |b| ∈ Icc (1/2:ℝ) 10)
    (hL : L ∈ Ioc (0:ℝ) (1/10^80)) (hh : h ∈ Icc (L^2) (L/10^10))
    (e : ℝ) (he : e^2 = 1) :
    let i := Frame.origin e he
    Pivot.Join.Data i (place hk.1 i) a b h L ∧ ‖(place hk.1 i).normal-i.normal‖ ≤ h/10^8 := by
  intro i
  have hp := (sq_pos_of_pos hL.1).trans_le hh.1
  have hv : ‖k.normal-f.normal‖ ≤ h/10^8 := by
    rcases hk.2 with ht|ht
    · rw [ht.1,sub_self,norm_zero]
      positivity
    exact ht.2.2.trans hc
  have hi := (distance hk.1 i).le.trans hv
  refine ⟨⟨rfl,rfl,rfl,rfl,hi.trans (by linarith only [hp]),ha,hb,?_,hL,hh⟩,hi⟩
  rcases hk.2 with ht|ht
  · exact .inl ⟨same_normal hk.1 i ht.1,ht.2⟩
  rcases (show 0 ≤ sine f k from ht.2.1).eq_or_lt with hs|hs
  · exact .inl ⟨same_normal hk.1 i (flat hk.1 hs.symm
      (by linarith only [hv,hh.2,hL.2])),ht.1.ge⟩
  exact .inr ⟨ht.1,by rw [tangent_dot]; exact hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Turn
end

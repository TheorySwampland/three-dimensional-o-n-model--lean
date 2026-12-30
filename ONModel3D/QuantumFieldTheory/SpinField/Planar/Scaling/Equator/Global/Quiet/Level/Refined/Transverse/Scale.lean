module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Atom
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith

/-! Scaling a transverse cut with the condition and both arms
preserves its dimensionless cone bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse

open Set Metric
open scoped Topology ComplexConjugate

variable {N S T : Set ℂ} {p q c x y z u v : ℂ} {r s t d ρ ε C : ℝ}

open scoped Pointwise

theorem outside_scaled (ht : 0 < t) (p : ℂ) (r : ℝ) :
    t • (closedBall p r)ᶜ = (closedBall (t • p) (t*r))ᶜ := by
  rw [← preimage_smul_inv₀ ht.ne',preimage_compl,preimage_smul_inv₀ ht.ne',
    smul_closedBall' ht.ne',Real.norm_of_nonneg ht.le]

theorem Patch.scale (h : Patch N z) (ht : 0 < t) : Patch (t • N) (t • z) := by
  obtain ⟨p,r,hr,hz,a,ha,he⟩ := h
  refine ⟨t • p,t*r,mul_pos ht hr,?_,t*a,mul_pos ht ha,?_⟩
  · rw [dist_smul₀,Real.norm_of_nonneg ht.le,hz]
  rcases he with he|he
  · left
    simpa only [smul_set_inter₀ ht.ne',smul_ball ht.ne',Real.norm_of_nonneg ht.le] using
      congrArg (fun A : Set ℂ => t • A) he
  right
  simpa only [smul_set_inter₀ ht.ne',outside_scaled ht,smul_ball ht.ne',Real.norm_of_nonneg ht.le]
    using congrArg (fun A : Set ℂ => t • A) he

def Crossing.scale (h : Crossing N c d) (ht : 0 < t) : Crossing (t • N) (t • c) (t*d) := by
  classical
  refine ⟨t*h.radius,?_,t*h.margin,?_,h.C,h.pos,h.points.image (fun z => t • z),?_,?_,?_⟩
  · constructor <;> linarith only [mul_lt_mul_of_pos_left h.mid.1 ht,mul_lt_mul_of_pos_left h.mid.2 ht]
  · exact ⟨mul_pos ht h.thin.1,by linarith only [mul_lt_mul_of_pos_left h.thin.2 ht]⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    rw [dist_smul₀,Real.norm_of_nonneg ht.le,h.on z hz]
  · intro y hy he
    rw [frontier,closure_smul₀' ht.ne',interior_smul₀ ht.ne',← smul_set_sdiff₀ ht.ne'] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    have hr : |dist (t • x) (t • c) - t*h.radius| = t * |dist x c - h.radius| := by
      rw [dist_smul₀,Real.norm_of_nonneg ht.le,← mul_sub,abs_mul,abs_of_pos ht]
    rw [hr] at he
    obtain ⟨z,hz,hi⟩ := h.near x hx ((mul_lt_mul_iff_right₀ ht).mp he)
    refine ⟨t • z,Finset.mem_image.mpr ⟨z,hz,rfl⟩,?_⟩
    rw [hr,dist_smul₀,Real.norm_of_nonneg ht.le,mul_left_comm h.C]
    exact mul_le_mul_of_nonneg_left hi ht.le
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  exact (h.patch z hz).scale ht

theorem Geometry.scale (h : Geometry N S T c d) (ht : 0 < t) :
    Geometry (t • N) (t • S) (t • T) (t • c) (t*d) := by
  have hh {A B : Set ℂ} (hd : Disjoint A B) : Disjoint (t • A) (t • B) := by
    rw [← preimage_smul_inv₀ ht.ne',← preimage_smul_inv₀ ht.ne']
    exact hd.preimage _
  refine ⟨h.open_base.smul₀ ht.ne',h.bounded_base.smul₀ t,h.open_left.smul₀ ht.ne',
    h.bounded_left.smul₀ t,h.open_right.smul₀ ht.ne',h.bounded_right.smul₀ t,hh h.left,hh h.right,
    ⟨c,h.center,rfl⟩,?_,?_,h.across.map (fun w => w.scale ht)⟩
  · have he : t • S ⊆ t • closedBall c (d/4) := image_mono h.inner
    rwa [smul_closedBall' ht.ne',Real.norm_of_nonneg ht.le,← mul_div_assoc] at he
  rw [← outside_scaled ht]
  exact image_mono h.outer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Cost
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The fourth-power spacing constraint improves under contraction of the local test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Metric Filter Real
open Refined.Dyadic (Small Supports cost Decay)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Pointwise Topology Classical

variable {U A B : Set ℂ} {K : Finset (ℂ × ℝ)} {n : ℕ} {s R t C γ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}

theorem frontier_scale (ht : 0 < t) (S : Set ℂ) :
    frontier (t • S) = t • frontier S := by
  rw [frontier,closure_smul₀' ht.ne',interior_smul₀ ht.ne',← smul_set_sdiff₀ ht.ne']
  rfl

theorem supports_scale (h : Supports K s R n U A B) (ht : 0 < t) (hu : t ≤ 1) :
    Supports (K.image (fun i => t • i)) (t*s) R n (t • U) (t • A) (t • B) := by
  have hp : (t*s)^4 ≤ t*s^4 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (Dyadic.fourth_le ht hu) (by positivity)
  refine ⟨Finset.card_image_le.trans h.count,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h₁,h₂⟩ := h.centers a ha
    change ‖t • a.1‖ ≤ R ∧ t * a.2 ≤ R
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) hu).trans h₁,
      (mul_le_of_le_one_left ((by positivity : 0 ≤ s^4).trans (h.inner a ha)) hu).trans h₂⟩
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    exact hp.trans (mul_le_mul_of_nonneg_left (h.inner a ha) ht.le)
  · intro i hi j hj hne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
    rw [dist_smul₀,Real.norm_of_nonneg ht.le]
    exact hp.trans (mul_le_mul_of_nonneg_left (h.gap a ha b hb
      (fun e => hne (congrArg (fun u => t • u) e))) ht.le)
  rw [frontier_scale ht,frontier_scale ht,frontier_scale ht,← smul_set_union,← smul_set_union]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨a,ha,hd⟩ := mem_iUnion₂.mp (h.covers hz)
  refine mem_iUnion₂.mpr ⟨_,Finset.mem_image.mpr ⟨a,ha,rfl⟩,?_⟩
  change t • z ∈ sphere (t • a.1) (t*a.2)
  rw [mem_sphere,dist_smul₀,Real.norm_of_nonneg ht.le,mem_sphere.mp hd]

theorem small_scale (h : Dyadic.Small n s R U A B) (ht : 0 < t) (hu : t ≤ 1) :
    Dyadic.Small n (t*s) R (t • U) (t • A) (t • B) := by
  have hh {E F : Set ℂ} (hd : Disjoint E F) : Disjoint (t • E) (t • F) := by
    rw [← preimage_smul_inv₀ ht.ne',← preimage_smul_inv₀ ht.ne']
    exact hd.preimage _
  obtain ⟨K,hK⟩ := h.circles
  refine ⟨h.open₀.smul₀ ht.ne',h.open₁.smul₀ ht.ne',h.open₂.smul₀ ht.ne',?_,
    hh h.left,hh h.right,?_,?_,_,supports_scale hK ht hu⟩
  · rw [← smul_set_union,← smul_set_union]
    rintro _ ⟨z,hz,rfl⟩
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans_lt (mem_ball_zero_iff.mp (h.inside hz))
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [dist_smul₀,Real.norm_of_nonneg ht.le]
    linarith only [mul_le_mul_of_nonneg_left (h.far z hz v hv) ht.le]
  rw [← smul_set_union,← smul_set_union]
  rintro _ ⟨z,hz,rfl⟩ _ ⟨v,hv,rfl⟩
  rw [dist_smul₀,Real.norm_of_nonneg ht.le]
  linarith only [mul_le_mul_of_nonneg_left (h.size z hz v hv) ht.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end

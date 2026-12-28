module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Maximum

/-! Local classes are nested for outer radii at least one. A table
with no inner slots shows nonemptiness independently of the field
law. Hence a single largest response can be used for a finite range
of arities, cutoffs and local ball sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter Set NonGaussian
open Critical.Interaction (radius)
open Reheat (profile)
open QFTInfra.Foundation (Point Config)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t s : ℝ} {T : ℕ → ℝ} {P Q : FieldLaw 2} {N M : ℕ}

namespace Arrangement

def weaken (a : Arrangement N s) (hs : 1 ≤ s) (hn : N ≤ M) : Arrangement M s := by
  have hs' := zero_le_one.trans hs
  have hm : (N:ℝ)+1 ≤ M+1 := by exact_mod_cast Nat.add_le_add_right hn 1
  have he : Icc (s/(N+1)) (s*(N+1)) ⊆ Icc (s/(M+1)) (s*(M+1)) :=
    Icc_subset_Icc (div_le_div_of_nonneg_left hs' (by positivity) hm)
      (mul_le_mul_of_nonneg_left hm hs')
  exact ⟨a.pairs,a.size.trans hn,a.x,a.d,a.factors,a.left,a.right,
    fun i => (a.localBall i).trans hm,
    fun i => (Real.rpow_le_rpow_of_exponent_le hs
      (neg_le_neg (Nat.cast_le.mpr hn))).trans (a.cutoff i),
    he a.first,he a.second,he a.gap⟩

theorem nonempty (hs : 1 ≤ s) (hn : 1 ≤ N) : Nonempty (Arrangement N s) := by
  let x : Point 2 := Pi.single 0 s
  have hs' := zero_le_one.trans hs
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hx : radius x = s := by
    simp [x,radius,Pi.single_apply,Real.sqrt_sq hs']
  have hy : radius (-x) = s := by
    simp [x,radius,Pi.single_apply,Real.sqrt_sq hs']
  have he : x - -x = Pi.single 0 (s+s) := by
    rw [sub_neg_eq_add, Pi.single_add]
  have hh : radius (x - -x) = s+s := by
    rw [he]
    simp [radius,Pi.single_apply,Real.sqrt_sq (add_nonneg hs' hs')]
  have hd : 1 ≤ dist x (-x) := by
    rw [dist_eq_norm,he,Pi.norm_single,Real.norm_of_nonneg (add_nonneg hs' hs')]
    linarith
  have hlo : s/(N+1) ≤ s := div_le_self hs' (by linarith)
  have hup : s+s ≤ s*(N+1) := by
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith) hs'
  have hb : s ∈ Icc (s/(N+1)) (s*(N+1)) := ⟨hlo,(le_add_of_nonneg_right hs').trans hup⟩
  refine ⟨⟨0,Nat.zero_le _,![x,-x],fun _ => 1,⟨fun _ => ⟨zero_lt_one,le_rfl⟩,?_⟩,
    rfl,rfl,fun i => Fin.elim0 i,
    fun _ => Real.rpow_le_one_of_one_le_of_nonpos hs (neg_nonpos.mpr (Nat.cast_nonneg _)),
    by change radius x ∈ _; rwa [hx],by change radius (-x) ∈ _; rwa [hy],?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact hd
    · rw [dist_comm]
      exact hd
  change radius (x - -x) ∈ _
  rw [hh]
  exact ⟨hlo.trans (le_add_of_nonneg_right hs'),hup⟩

end Arrangement

theorem localClass_mono (hs : 1 ≤ s) (hn : N ≤ M) (P : FieldLaw 2) (Δ : ℝ) :
    localClass P Δ N s ⊆ localClass P Δ M s := by
  rintro _ ⟨a,rfl⟩
  exact ⟨a.weaken hs hn,rfl⟩

theorem common_witness (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t u Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hg : Relative (profile P)) (hs : 1 ≤ s) (Δ : ℝ) (hn : 1 ≤ N) :
    ∃ w ∈ localClass P Δ N s, ∀ k ≤ N, ∀ x ∈ localClass P Δ k s, |x| ≤ |w| := by
  obtain ⟨w,hw,hh⟩ := maximum_localClass hν hS hp h hT ht hg
    (zero_lt_one.trans_le hs) Δ (Arrangement.nonempty hs hn)
  refine ⟨w,hw,fun k hk x hx => ?_⟩
  obtain ⟨a,rfl⟩ := localClass_mono hs hk P Δ hx
  exact hh a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

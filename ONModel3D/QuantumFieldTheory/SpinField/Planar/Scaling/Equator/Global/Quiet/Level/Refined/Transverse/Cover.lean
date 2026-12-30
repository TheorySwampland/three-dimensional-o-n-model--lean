module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite conical covers can be combined. For a closed subset,
centers not belonging to the subset can be discarded after
narrowing the radial interval once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse

open Set Metric
open scoped Topology ComplexConjugate

variable {N S T : Set ℂ} {p q c x y z u v : ℂ} {r s t d ρ ε C : ℝ}

def Covered (S : Set ℂ) (c : ℂ) (ρ : ℝ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∃ Z : Finset ℂ, (∀ z ∈ Z, dist z c = ρ) ∧
    ∀ x ∈ S, |dist x c - ρ| < ε → ∃ z ∈ Z, dist x z ≤ C * |dist x c - ρ|

theorem Covered.mono (h : Covered S c ρ) (hs : T ⊆ S) : Covered T c ρ := by
  obtain ⟨a,b,ha,hb,Z,hz,ht⟩ := h
  exact ⟨a,b,ha,hb,Z,hz,fun x hx => ht x (hs hx)⟩

theorem Covered.empty (c : ℂ) (ρ : ℝ) : Covered ∅ c ρ :=
  ⟨1,1,one_pos,one_pos,∅,by simp,by simp⟩

theorem Covered.union (h : Covered S c ρ) (k : Covered T c ρ) : Covered (S ∪ T) c ρ := by
  classical
  obtain ⟨a,b,ha,hb,Z,hz,hs⟩ := h
  obtain ⟨u,v,hu,_,W,hw,ht⟩ := k
  refine ⟨min a u,max b v,lt_min ha hu,hb.trans_le (le_max_left ..),Z ∪ W,
    fun z he => (Finset.mem_union.mp he).elim (hz z) (hw z),?_⟩
  rintro x (hx|hx) he
  · obtain ⟨z,h₁,h₂⟩ := hs x hx (lt_min_iff.mp he).1
    exact ⟨z,Finset.mem_union_left _ h₁,h₂.trans (mul_le_mul_of_nonneg_right
      (le_max_left ..) (abs_nonneg _))⟩
  obtain ⟨z,h₁,h₂⟩ := ht x hx (lt_min_iff.mp he).2
  exact ⟨z,Finset.mem_union_right _ h₁,h₂.trans (mul_le_mul_of_nonneg_right
    (le_max_right ..) (abs_nonneg _))⟩

theorem misses (hc : IsCompact S) (h : ∀ x ∈ S, dist x c ≠ ρ) : Covered S c ρ := by
  rcases S.eq_empty_or_nonempty with he|he
  · rw [he]
    exact Covered.empty c ρ
  obtain ⟨z,hz,hl⟩ := hc.exists_isMinOn he (f := fun x => |dist x c - ρ|)
    (((continuous_id.dist continuous_const).sub continuous_const).abs.continuousOn)
  exact ⟨_,1,abs_pos.mpr (sub_ne_zero.mpr (h z hz)),one_pos,∅,by simp,
    fun _ hx ht => ((hl hx).not_gt ht).elim⟩

theorem covered_sphere (h : ρ ∉ bad c p r) (hr : 0 < ρ) : Covered (sphere p r) c ρ := by
  classical
  by_cases he : ∃ z ∈ sphere p r, dist z c = ρ
  · obtain ⟨z,hz,hc⟩ := he
    have hp := avoid_center h (mem_sphere.mp hz) hc
    refine ⟨1,_,one_pos,rate_pos hp hr z,{z,back c p (conj (align c p z))},?_,?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact hc
      rw [Finset.mem_singleton.mp hw]
      exact reflected hp hc
    intro x hx hd
    obtain ⟨y,hy,ht⟩ := circle_bound h hr (mem_sphere.mp hz) hc (mem_sphere.mp hx) hd
    exact ⟨y,by simpa only [Finset.mem_insert,Finset.mem_singleton] using hy,ht⟩
  exact misses (isCompact_sphere ..) fun _ hx hc => he ⟨_,hx,hc⟩

theorem covered_finite {K : Finset (ℂ × ℝ)} (h : ∀ i ∈ K, ρ ∉ bad c i.1 i.2)
    (hr : 0 < ρ) : Covered (⋃ i ∈ K, sphere i.1 i.2) c ρ := by
  classical
  induction K using Finset.induction_on with
  | empty => simpa using Covered.empty c ρ
  | insert i K _ ih =>
    rw [show (⋃ j ∈ insert i K, sphere j.1 j.2) =
        sphere i.1 i.2 ∪ ⋃ j ∈ K, sphere j.1 j.2 by ext; simp]
    exact (covered_sphere (h i (Finset.mem_insert_self ..)) hr).union
      (ih (fun _ hi => h _ (Finset.mem_insert_of_mem hi)))

private theorem trim (hs : IsClosed S) (hc : 0 < C) (Z : Finset ℂ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Z, ∀ x ∈ S, dist x z < C * ε → z ∈ S := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | insert z Z _ ih =>
    obtain ⟨a,ha,h⟩ := ih
    by_cases hz : z ∈ S
    · refine ⟨a,ha,fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact fun _ _ _ => hz
      exact h _ hw
    obtain ⟨b,hb,ht⟩ := isOpen_iff.mp hs.isOpen_compl z hz
    refine ⟨min a (b/C),lt_min ha (div_pos hb hc),?_⟩
    intro w hw x hx hd
    rcases Finset.mem_insert.mp hw with rfl|hw
    · have he := hd.trans_le (mul_le_mul_of_nonneg_left (min_le_right ..) hc.le)
      rw [mul_div_cancel₀ _ hc.ne'] at he
      exact (ht (mem_ball.mpr he) hx).elim
    exact h w hw x hx (hd.trans_le (mul_le_mul_of_nonneg_left (min_le_left ..) hc.le))

theorem Covered.closed (h : Covered S c ρ) (hs : IsClosed S) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∃ Z : Finset ℂ, (∀ z ∈ Z, z ∈ S ∧ dist z c = ρ) ∧
      ∀ x ∈ S, |dist x c - ρ| < ε → ∃ z ∈ Z, dist x z ≤ C * |dist x c - ρ| := by
  classical
  obtain ⟨a,b,ha,hb,Z,hz,ht⟩ := h
  obtain ⟨u,hu,hk⟩ := trim hs hb Z
  refine ⟨min a u,b,lt_min ha hu,hb,Z.filter (· ∈ S),?_,?_⟩
  · intro z he
    obtain ⟨hi,hj⟩ := Finset.mem_filter.mp he
    exact ⟨hj,hz z hi⟩
  intro x hx hd
  obtain ⟨z,hi,he⟩ := ht x hx (lt_min_iff.mp hd).1
  exact ⟨z,Finset.mem_filter.mpr ⟨hi,hk z hi x hx
    (he.trans_lt (mul_lt_mul_of_pos_left (lt_min_iff.mp hd).2 hb))⟩,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse

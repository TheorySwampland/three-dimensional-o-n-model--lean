module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Island.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Island.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Pass
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small entropy of a thin island in the measured layer

The roof is separated from both sides, so a bounded number of cells
controls a moment of the logarithm of the amplitude. The classical
information of the island with the far sites is that of a slit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Plane (layer sample place record)
open Prior (flat point excess)
open Prior.Sheet (Covered)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {l p C : ℝ} {I P Q : Finset Site}

/-- Moment bound for one block with the constants already fixed. -/
def Local (p C : ℝ) : Prop := ∀ (n s : ℕ) (o : Site),
  1 ≤ s → move o (box (8*s)) ⊆ box n → ∀ J P Q : Finset Site, J ⊆ box n → Covered 2 1 J →
    P ⊆ move o (box s) → Q ⊆ box n → Disjoint Q (move o (box (2*s))) →
    Disjoint P J → Disjoint Q J →
      Integrable (fun σ => |point (sample n) J P Q σ| ^ p) (sample n).toMeasure ∧
      (∫ σ, |point (sample n) J P Q σ| ^ p ∂(sample n).toMeasure) ≤ C

theorem cell_moment (h : Local p C) (hp : 1 < p) (hC : 0 ≤ C) (hl : 1 ≤ l)
    (hi : I ⊆ box n) (hs : Covered 2 1 I) (hP : ∀ x ∈ P, ∀ y ∈ P, ‖x - y‖ ≤ l)
    (hn : ∀ x ∈ P, ‖x‖ + 16*l ≤ n) (hq : Q ⊆ box n) (hd : ∀ x ∈ P, ∀ y ∈ Q, 4*l < ‖x - y‖)
    (h₁ : Disjoint P I) (h₂ : Disjoint Q I) :
    Integrable (fun σ => |point (sample n) I P Q σ| ^ p) (sample n).toMeasure ∧
      (∫ σ, |point (sample n) I P Q σ| ^ p ∂(sample n).toMeasure) ≤ C := by
  rcases P.eq_empty_or_nonempty with rfl|⟨o,ho⟩
  · have he : (fun σ => |point (sample n) I ∅ Q σ| ^ p) = fun _ => 0 := by
      funext σ
      simp only [point,Finset.union_empty]
      rw [show ∀ a b : ℝ, a + b - b - a = 0 by intros; ring,abs_zero,
        Real.zero_rpow (by linarith only [hp])]
    rw [he]
    exact ⟨integrable_const _,by simpa using hC⟩
  have h₃ := (Nat.ceil_lt_add_one (zero_le_one.trans hl)).le
  have h₄ : 1 ≤ ⌈l⌉₊ := Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hl)
  refine h n ⌈l⌉₊ o h₄ (fun x hx => mem_box.mpr ?_) I P Q hi hs
    (fun x hx => mem_cube.mpr ((hP x hx o ho).trans (Nat.le_ceil _))) hq
    (Finset.disjoint_left.mpr fun y hy hz => ?_) h₁ h₂
  · have h₅ := mem_cube.mp hx
    push_cast at h₅
    linarith only [h₅,h₃,hl,hn o ho,norm_sub_norm_le x o]
  have h₅ := mem_cube.mp hz
  rw [norm_sub_rev] at h₅
  push_cast at h₅
  linarith only [h₅,h₃,hl,hd o ho y hy]

theorem choose_small {q A δ : ℝ} (hq : 0 < q) (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ A * ε^q ≤ δ := by
  refine ⟨(δ/(A+1))^(1/q),by positivity,?_⟩
  rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hq.ne',Real.rpow_one,← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  linarith only [hδ,mul_comm A δ]

theorem position_le (ω : Circle × ℂ) (i j : Sweep.Site) :
    ‖position ω i - position ω j‖ ≤ |(i 0 : ℝ) - j 0| + |(i 1 : ℝ) - j 1| := by
  rw [position,position,← map_sub,LinearIsometryEquiv.norm_map,add_sub_add_right_eq_sub,← map_sub]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
  rw [embed_re,embed_im,Pi.sub_apply,Pi.sub_apply,Int.cast_sub,Int.cast_sub]

/-- Moment of the logarithm of the amplitude below the roof. -/
theorem excess_moment {M X : Finset Sweep.Site} {ω : Circle × ℂ} {K : ℕ} {s r : ℝ}
    (h : Local p C) (hp : 1 < p) (hC : 0 ≤ C) (hl : 64 ≤ s*r)
    (hK : (4+s)*r ≤ K*(s/64*r)) (hr' : 3 ≤ r) (hn : (4+s)*r + 16*(s/64*r) ≤ n)
    (hM : M ⊆ layer n) (hx : X ⊆ layer n \ M) (hX : X.Nonempty)
    (hb : ∀ i ∈ X, ‖place i‖ ≤ 3*r+2)
    (hd : ∀ i ∈ layer n, ∀ j ∈ X, ‖position ω i - position ω j‖ ≤ s*r → i ∈ M ∪ X) :
    (∫ σ, excess n M X (layer n \ (M ∪ X)) (shell n X (s/2*r)) σ ^ p ∂(sample n).toMeasure) ≤
      ((2*(cells K).card : ℕ) * (1+C))^p := by
  let B := layer n \ (M ∪ X)
  let T := shell n X (s/2*r)
  have hl' : 1 ≤ s/64*r := by linarith only [hl]
  have hl₀ : 0 < s/64*r := zero_lt_one.trans_le hl'
  have hbx : X ⊆ layer n := hx.trans Finset.sdiff_subset
  have hB : B ⊆ layer n := Finset.sdiff_subset
  have hT : T ⊆ box n := Finset.filter_subset _ _
  have hxM : Disjoint (flat X) (flat M) := Finset.disjoint_left.mpr fun x h₁ h₂ => by
    obtain ⟨i,hi,rfl⟩ := flat_mem.mp h₁
    exact (Finset.mem_sdiff.mp (hx hi)).2 (place_mem.mp h₂)
  have hbM : Disjoint (flat B) (flat M ∪ flat X) := Finset.disjoint_left.mpr fun x h₁ h₂ => by
    obtain ⟨i,hi,rfl⟩ := flat_mem.mp h₁
    refine (Finset.mem_sdiff.mp hi).2 (Finset.mem_union.mpr ?_)
    exact (Finset.mem_union.mp h₂).imp place_mem.mp place_mem.mp
  have htf (A : Finset Sweep.Site) : Disjoint T (flat A) := Finset.disjoint_left.mpr fun x h₁ h₂ => by
    have h₃ := (mem_shell.mp h₁).2.1
    have h₄ := flat_flat A x h₂
    omega
  have far {i j : Sweep.Site} (hi : i ∈ B) (hj : j ∈ X) : s*r < ‖position ω i - position ω j‖ := by
    by_contra! hh
    exact (Finset.mem_sdiff.mp hi).2 (hd i (hB hi) j hj hh)
  have hxB : ∀ x ∈ flat X, ∀ y ∈ flat B, 4*(s/64*r) < ‖x - y‖ := fun x h₁ y h₂ => by
    obtain ⟨j,hj,rfl⟩ := flat_mem.mp h₁
    obtain ⟨i,hi,rfl⟩ := flat_mem.mp h₂
    have h₃ := far hi hj
    have h₄ := spot_le ω (place i) (place j)
    rw [spot_place,spot_place,norm_sub_rev (place i)] at h₄
    linarith only [h₃,h₄,hl]
  have htx : ∀ x ∈ T, ∀ y ∈ flat X ∪ flat B, 4*(s/64*r) < ‖x - y‖ := fun x h₁ y h₂ => by
    rcases Finset.mem_union.mp h₂ with h₂|h₂
    · obtain ⟨i,hi,rfl⟩ := flat_mem.mp h₂
      linarith only [shell_inner h₁ hi,hl]
    obtain ⟨i,hi,rfl⟩ := flat_mem.mp h₂
    obtain ⟨j,hj,he⟩ := depth_attained (p := i 0) (q := i 1) hX
    have h₃ := (far hi hj).trans_le (position_le ω i j)
    rw [← he] at h₃
    have h₄ : 2*(s/2*r) ≤ depth X (i 0) (i 1) := by linarith only [h₃]
    linarith only [shell_outer h₁ h₄,hl]
  have hk₁ : ∀ x ∈ flat X, ‖x‖ ≤ (4+s)*r := fun x h₁ => by
    obtain ⟨i,hi,rfl⟩ := flat_mem.mp h₁
    linarith only [hb i hi,hr',hl]
  have hk₂ : ∀ x ∈ T, ‖x‖ ≤ (4+s)*r := fun x h₁ => by
    linarith only [shell_bounded hX hb h₁,hr',hl]
  obtain ⟨I,hI,h₁⟩ := point_cells (sample n) (flat M) (flat X) (flat B) (cells K) (cell (s/64*r))
    (fun x hx => cell_mem hl₀ ((hk₁ x hx).trans hK)) hxM
  obtain ⟨I',hI',h₂⟩ := point_cells (sample n) (flat M) T (flat X ∪ flat B) (cells K)
    (cell (s/64*r)) (fun x hx => cell_mem hl₀ ((hk₂ x hx).trans hK)) (htf M)
  let f : Site ⊕ Site → SpinConfiguration 2 → ℝ := Sum.elim
    (fun k => point (sample n) (I k) ((flat X).filter (cell (s/64*r) · = k)) (flat B))
    (fun k => point (sample n) (I' k) (T.filter (cell (s/64*r) · = k)) (flat X ∪ flat B))
  have near {A : Finset Site} {k : Site} : ∀ x ∈ A.filter (cell (s/64*r) · = k),
      ∀ y ∈ A.filter (cell (s/64*r) · = k), ‖x - y‖ ≤ s/64*r := fun x hx y hy =>
    cell_near hl₀ ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hf : ∀ k ∈ (cells K).disjSum (cells K),
      Integrable (fun σ => |f k σ|^p) (sample n).toMeasure ∧
        (∫ σ, |f k σ|^p ∂(sample n).toMeasure) ≤ C := by
    intro k hk
    rcases Finset.mem_disjSum.mp hk with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
    · obtain ⟨_,g₂,g₃⟩ := hI q hq
      refine cell_moment h hp hC hl' (g₂.trans (Finset.union_subset (flat_box hM) (flat_box hbx)))
        (sheets (X := X) (n := n) (ρ := s/2*r) fun x hx => Or.inl ?_) near (fun x hx => ?_)
        (flat_box hB) (fun x hx => hxB x (Finset.mem_filter.mp hx).1) g₃ (hbM.mono_right g₂)
      · exact (Finset.mem_union.mp (g₂ hx)).elim (flat_flat M x) (flat_flat X x)
      linarith only [hk₁ x (Finset.mem_filter.mp hx).1,hn]
    obtain ⟨_,g₂,g₃⟩ := hI' q hq
    refine cell_moment h hp hC hl' (g₂.trans (Finset.union_subset (flat_box hM) hT))
      (sheets (X := X) (n := n) (ρ := s/2*r) fun x hx => ?_) near (fun x hx => ?_)
      (Finset.union_subset (flat_box hbx) (flat_box hB))
      (fun x hx => htx x (Finset.mem_filter.mp hx).1) g₃ (Finset.disjoint_of_subset_right g₂ ?_)
    · exact (Finset.mem_union.mp (g₂ hx)).imp (flat_flat M x) id
    · linarith only [hk₂ x (Finset.mem_filter.mp hx).1,hn]
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hxM,(htf X).symm⟩,
      Finset.disjoint_union_right.mpr ⟨hbM.mono_right Finset.subset_union_left,(htf B).symm⟩⟩
  refine moment_sum ((cells K).disjSum (cells K)) f hp hC
    (by rw [Finset.card_disjSum,two_mul]) (fun k hk => (hf k hk).1) (fun k hk => (hf k hk).2)
    (fun σ => le_max_left _ _) fun σ => ?_
  rw [Finset.sum_disjSum]
  refine max_le (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (add_le_add ?_ ?_)
  · refine le_trans ?_ (h₁ σ)
    have := le_abs_self (point (sample n) (flat M) (flat X) (flat B) σ)
    have := abs_nonneg (point (sample n) (flat M) (flat X) (flat B) σ)
    linarith
  rw [point_swap]
  exact (le_abs_self _).trans (h₂ σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end

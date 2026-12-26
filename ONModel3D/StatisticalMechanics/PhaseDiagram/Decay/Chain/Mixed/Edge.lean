module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Expansion

/-! Interpolation at a magnetic label in a matching. An edge to either of the two
planar directions interpolates exactly. For one further magnetic label outside the plane,
the error can be charged to the same-sign planar word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {f g h : Fin N → ℝ} {B : ℝ}

open Selector.Circle (edgeProd matchings mem_matchings)

/-- The coefficient of the negative direction when projecting onto the line through `g`. -/
def ratio (i : Fin N) (f g : Fin N → ℝ) := skew i f g / 2

theorem ratio_bounds (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 ≤ 1) :
    0 ≤ ratio i f g ∧ ratio i f g ≤ 1 := by
  have h := skew_bounds hf hg
  unfold ratio
  constructor <;> linarith

theorem ratio_self (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1) : ratio i g g = 0 := by
  simp only [ratio,skew,← sq,hg,sub_self,zero_div]

theorem ratio_neg (i : Fin N) (f g : Fin N → ℝ) : ratio i f (-g) = 1 - ratio i f g := by
  simp only [ratio,skew,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  ring

theorem ratio_left (i : Fin N) (f g : Fin N → ℝ) : ratio i (-f) g = 1 - ratio i f g := by
  simp only [ratio,skew,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  ring

theorem ratio_plane (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1) (f : Fin N → ℝ)
    (hh : h = g ∨ h = -g) :
    ratio i f h - ((1 - ratio i f g) * ratio i g h + ratio i f g * ratio i (-g) h) = 0 := by
  rcases hh with rfl | rfl <;> simp only [ratio_neg,ratio_left,ratio_self hg] <;> ring

theorem ratio_error (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1)
    (hh : ∑ a ∈ Finset.univ.erase i, h a ^ 2 ≤ 1) :
    |ratio i f h - ((1 - ratio i f g) * ratio i g h + ratio i f g * ratio i (-g) h)| ≤ 1 := by
  have h1 := ratio_bounds hf hg.le
  have h2 := ratio_bounds hg.le hh
  have h3 := ratio_bounds hf hh
  rw [ratio_left,abs_le]
  constructor <;> nlinarith

section Edges

variable {ι : Type} [Fintype ι] [LinearOrder ι] {s : Finset ι} {m : ι}
  {σ : Equiv.Perm ι} {V W : ι → Fin N → ℝ}

/-- The factor on the first edge, leaving the other labels unchanged. -/
def links (i : Fin N) (σ : Equiv.Perm ι) (V : ι → Fin N → ℝ) :=
  edgeProd (fun k l => ratio i (V k) (V l)) σ

def rest (i : Fin N) (m : ι) (σ : Equiv.Perm ι) (V : ι → Fin N → ℝ) :=
  ∏ k ∈ (Finset.univ.filter fun k => k < σ k).erase m, ratio i (V k) (V (σ k))

theorem rest_congr (hσ : σ ∈ matchings s) (hm : ∀ k, m ≤ k)
    (h : ∀ k ∈ s, k ≠ m → k ≠ σ m → V k = W k) :
    rest i m σ V = rest i m σ W := by
  obtain ⟨hin,hmem⟩ := mem_matchings.mp hσ
  refine Finset.prod_congr rfl fun k hk => ?_
  have h1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2
  have h2 := Finset.ne_of_mem_erase hk
  have h3 : σ k ≠ m := (lt_of_le_of_lt (hm _) h1).ne'
  have h4 : k ≠ σ m := fun e => h3 (by rw [e,hin])
  rw [h k ((hmem k).mp h1.ne') h2 h4,
    h (σ k) ((hmem (σ k)).mp (by rw [hin]; exact h1.ne)) h3 (fun e => h2 (σ.injective e))]

theorem first_link (hσ : σ ∈ matchings s) (hs : m ∈ s) (hm : ∀ k, m ≤ k)
    (h : ∀ k ∈ s, k ≠ m → V k = W k) :
    links i σ V = ratio i (V m) (W (σ m)) * rest i m σ W := by
  obtain ⟨hin,hmem⟩ := mem_matchings.mp hσ
  have h1 := (hmem m).mpr hs
  have h2 : m ∈ Finset.univ.filter fun k => k < σ k :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne (hm _) h1.symm⟩
  have h3 := h _ ((hmem (σ m)).mp (by rw [hin,ne_comm]; exact h1)) h1
  rw [← rest_congr hσ hm (fun k hk hkm _ => h k hk hkm),← h3]
  exact (Finset.mul_prod_erase _ _ h2).symm

theorem edge_error (hσ : σ ∈ matchings s) (hs : m ∈ s) (hm : ∀ k, m ≤ k)
    (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1) (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1)
    (hB : 0 ≤ B) (hV : ∀ k, ∑ a ∈ Finset.univ.erase i, V k a ^ 2 ≤ 1)
    (hW : ∀ k, ∑ a ∈ Finset.univ.erase i, W k a ^ 2 ≤ 1)
    (hr : ∀ k ∈ s, k ≠ m → (V k = g ∨ V k = -g) ∨
      (1 ≤ B ∧ W k = -g ∧ ∀ l ∈ s, l ≠ m → l ≠ k → V l = W l))
    (A : (Fin N → ℝ) → ι → Fin N → ℝ) (h0 : ∀ u, A u m = u)
    (h1 : ∀ u, ∀ k ∈ s, k ≠ m → A u k = V k) (h2 : W m = g) :
    |links i σ (A f) - ((1 - ratio i f g) * links i σ (A g) + ratio i f g * links i σ (A (-g)))| ≤
      B * links i σ W := by
  have h3 (u) := first_link (i := i) hσ hs hm (h1 u)
  rw [h3,h3,h3,h0,h0,h0,← mul_assoc,← mul_assoc (ratio i f g),← add_mul,← sub_mul,abs_mul]
  obtain ⟨hin,hmem⟩ := mem_matchings.mp hσ
  have h4 := (hmem m).mpr hs
  rcases hr (σ m) ((hmem (σ m)).mp (by rw [hin,ne_comm]; exact h4)) h4 with h5 | ⟨h5,h6,h7⟩
  · rw [ratio_plane hg f h5,abs_zero,zero_mul]
    exact mul_nonneg hB (Finset.prod_nonneg fun k _ => (ratio_bounds (hW k) (hW _)).1)
  · have h8 : 0 ≤ rest i m σ W := Finset.prod_nonneg fun k _ => (ratio_bounds (hW k) (hW _)).1
    rw [rest_congr hσ hm h7,abs_of_nonneg h8,first_link hσ hs hm (V := W) (W := W) (fun _ _ _ => rfl),
      h2,h6,ratio_neg,ratio_self hg,sub_zero,one_mul]
    exact mul_le_mul_of_nonneg_right ((ratio_error hf hg (hV _)).trans h5) h8

end Edges


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end

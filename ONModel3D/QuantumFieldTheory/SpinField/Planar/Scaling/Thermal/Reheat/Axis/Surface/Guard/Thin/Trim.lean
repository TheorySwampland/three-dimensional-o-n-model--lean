module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Corner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Slit.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Faint.Single
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A bounded number of pieces of small diameter is inexpensive.
Use the corner comparison at the actual rounded lattice radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Faint

open Critical Filter Finset StatisticalMechanics QFTInfra.Foundation
open Equator.Arm.Opening.Guard (Flat mem_cube)
open Equator.Arm.Opening.Guard.Faint (cover core divide)
open Recovery (location)

theorem trim (hc : Corner) (N : ℕ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∃ g : ℝ, 0 < g ∧ Eventual fun β r => ∀ (κ : Site → Fin N) (P P' Q : Finset Site), Flat P →
      P' ⊆ P → (∀ x ∈ P \ P', ∀ y ∈ P \ P', κ x = κ y → ‖x - y‖ ≤ g*r) →
      (∀ x ∈ P, ∀ y ∈ Q, s*r ≤ ‖x - y‖) →
        information β ∅ P Q ≤ information β ∅ P' Q + ε := by
  classical
  obtain ⟨m,d,hd₀,hm⟩ := hc (ε/((N:ℝ)+1)) (by positivity)
  let g := s / (2*((m:ℝ)+1))
  have hg : 0 < g := by positivity
  refine ⟨g,hg,d/(g+1),by positivity,?_⟩
  have ht : Tendsto (fun r : ℝ => ⌈g*r⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop hg)
  filter_upwards [ht.eventually hm,eventually_ge_atTop (1:ℝ),
    (tendsto_id.const_mul_atTop hs).eventually_gt_atTop (2*(m:ℝ))] with r hr h₁ hl β hb
  have h₀ := zero_lt_one.trans_le h₁
  have hβ : (⌈g*r⌉₊:ℝ)*Thermal.m β ≤ d := by
    rw [le_div_iff₀ (by positivity)] at hb
    have ht : (⌈g*r⌉₊:ℝ) ≤ (g+1)*r := by
      linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ g*r),h₁]
    exact (mul_le_mul_of_nonneg_right ht (m_nonneg (Length.in_band β.property))).trans
      (le_trans (le_of_eq (by ring)) hb)
  specialize hr β hβ
  intro κ P P' Q hP hP' hκ hd
  have hl' : 2*(m:ℝ) < s*r := hl
  have hmg : (m:ℝ)*⌈g*r⌉₊ < s*r := by
    have h₁ : (⌈g*r⌉₊:ℝ) < g*r + 1 := Nat.ceil_lt_add_one (by positivity)
    have h₂ : 2*((m:ℝ)+1)*g = s := mul_div_cancel₀ _ (by positivity)
    have h₃ := mul_le_mul_of_nonneg_left h₁.le (Nat.cast_nonneg (α := ℝ) m)
    have h₄ : 2*((m:ℝ)+1)*(g*r) = s*r := by rw [← mul_assoc,h₂]
    have h₅ : 0 < g*r := by positivity
    linarith only [h₃,h₄,h₅,hl']
  let A (i : ℕ) := (P \ P').filter fun x => (κ x).val = i
  have hA : (range N).biUnion A = P \ P' := by
    ext x
    simp only [A,mem_biUnion,mem_range,mem_filter]
    exact ⟨fun ⟨_,_,hx,_⟩ => hx,fun hx => ⟨_,(κ x).isLt,hx,rfl⟩⟩
  have hu : P = P' ∪ (range N).biUnion A := by rw [hA,union_sdiff_of_subset hP']
  have hstep (i : ℕ) : information β (P' ∪ (range i).biUnion A) (A i) Q ≤ ε/((N:ℝ)+1) := by
    rcases (A i).eq_empty_or_nonempty with h|⟨o,ho⟩
    · rw [h,Shift.cmi_empty]
      positivity
    have ho' := mem_filter.mp ho
    refine hr o _ (A i) Q ?_ ?_ ?_
    · intro x hx
      refine hP x ((mem_union.mp hx).elim (fun h => hP' h) fun h => ?_)
      obtain ⟨_,_,h⟩ := mem_biUnion.mp h
      exact (mem_sdiff.mp (mem_filter.mp h).1).1
    · intro x hx
      have hx' := mem_filter.mp hx
      exact mem_cube.mpr ((hκ x hx'.1 o ho'.1 (Fin.ext (hx'.2.trans ho'.2.symm))).trans
        (Nat.le_ceil _))
    refine disjoint_left.mpr fun y hy hy' => ?_
    have h₁ := mem_cube.mp hy'
    push_cast at h₁
    have h₂ := hd o (mem_sdiff.mp ho'.1).1 y hy
    rw [norm_sub_rev] at h₂
    linarith only [h₁,h₂,hmg]
  have hsum := sum_le_card_nsmul (range N) _ _ fun i _ => hstep i
  rw [Shift.chain,card_range,nsmul_eq_mul] at hsum
  have hb : (N:ℝ)*(ε/((N:ℝ)+1)) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hε]
  conv_lhs => rw [hu]
  rw [successive,empty_union]
  exact add_le_add_right (hsum.trans hb) _

theorem pieces (β : Length.Band) (A : ℕ → Finset Site) (N : ℕ) (Q : Finset Site)
    (hA : ∀ i < N, ∀ k < i, Disjoint (A i) (A k)) :
    information β ∅ ((range N).biUnion A) Q ≤
      ∑ i ∈ range N, information β ∅ (A i) (Q ∪ (range i).biUnion A) := by
  classical
  rw [← Shift.chain]
  refine sum_le_sum fun i hi => ?_
  rw [empty_union]
  let J := (range i).biUnion A
  have hd : Disjoint (A i) J := (disjoint_biUnion_right _ _ _).mpr fun k hk =>
    hA i (mem_range.mp hi) k (mem_range.mp hk)
  have h := successive β ∅ J Q (A i)
  have hn := cmi_nonneg (J := ∅) β hd
  rw [empty_union,swap β ∅ (J ∪ Q),swap β ∅ J,swap β J Q,union_comm J Q] at h
  linarith only [h,hn]

variable {p q : Point 2}

theorem gaps (hc : Corner) (hpq : p ≠ q) {N : ℕ} (hN : 0 < N) {s ε : ℝ} (hs : 0 < s)
    (hε : 0 < ε) : ∃ R τ : ℝ, 0 < R ∧ R < ‖q - p‖/(2*N) ∧ 0 < τ ∧ Eventual fun β r =>
      ∀ (a : Spacing) (P Q : Finset Site), a.val = r⁻¹ → Flat P →
        (∀ x ∈ P, ∃ c ∈ segment ℝ p q, dist (location a x) c ≤ τ) →
        (∀ x ∈ P, ∀ y ∈ Q, s*r ≤ ‖x - y‖) →
          information β ∅ P Q ≤ information β ∅ (core p q N R a P) Q + ε := by
  classical
  obtain ⟨g,hg,d,hd₀,ht⟩ := trim hc (N+1) hs hε
  obtain ⟨R,τ,hR,hR',hτ,hh⟩ := cover hpq hN (half_pos hg)
  refine ⟨R,τ,hR,hR',hτ,d,hd₀,?_⟩
  filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with r hr h₀ β hβ a P Q ha hP hn hd
  have hex (x : Site) : ∃ i : Fin (N+1), x ∈ P \ core p q N R a P →
      dist (location a x) (divide p q N i.val) ≤ g/2 := by
    by_cases hx : x ∈ P \ core p q N R a P
    · obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
      rcases hh _ (hn x hx) with h|⟨i,hi,h⟩
      · exact (hx' (Finset.mem_filter.mpr ⟨hx,h⟩)).elim
      exact ⟨⟨i,Nat.lt_succ_of_le hi⟩,fun _ => h⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose κ hκ using hex
  refine hr β hβ κ P _ Q hP (Finset.filter_subset _ _) (fun x hx y hy he => ?_) hd
  have h₁ := hκ x hx
  have h₂ := hκ y hy
  rw [← he] at h₂
  have h₃ := dist_triangle_right (location a x) (location a y) (divide p q N (κ x).val)
  rw [Recovery.Block.Unit.distance a x y,ha,inv_mul_eq_div] at h₃
  exact (div_le_iff₀ h₀).mp (by linarith only [h₁,h₂,h₃])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Faint

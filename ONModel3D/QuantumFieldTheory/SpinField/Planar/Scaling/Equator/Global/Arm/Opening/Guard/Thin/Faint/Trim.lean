module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Shift.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Discarding small pieces of a planar set

A bounded number of pieces of small diameter costs little information
about spins at a fixed fraction of the scale. The rest of a planar set is
kept, and disjoint pieces are read one after the other. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Faint

open MeasureTheory Filter Finset StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem trim (hc : Corner ν) (N : ℕ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ r : ℝ in atTop, ∀ (κ : Site → Fin N) (P P' Q : Finset Site), Flat P →
      P' ⊆ P → (∀ x ∈ P \ P', ∀ y ∈ P \ P', κ x = κ y → ‖x - y‖ ≤ g*r) →
      (∀ x ∈ P, ∀ y ∈ Q, s*r ≤ ‖x - y‖) →
        Layer.cmi ν ∅ P Q ≤ Layer.cmi ν ∅ P' Q + ε := by
  classical
  obtain ⟨m,hm⟩ := hc (ε/((N:ℝ)+1)) (by positivity)
  let g := s / (2*((m:ℝ)+1))
  have hg : 0 < g := by positivity
  refine ⟨g,hg,?_⟩
  have ht : Tendsto (fun r : ℝ => ⌈g*r⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop hg)
  filter_upwards [ht.eventually hm,eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_mul_atTop hs).eventually_gt_atTop (2*(m:ℝ))] with r hr h₀ hl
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
  have hstep (i : ℕ) : Layer.cmi ν (P' ∪ (range i).biUnion A) (A i) Q ≤ ε/((N:ℝ)+1) := by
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

theorem pieces (hν : IsFreeBoundaryState betaChi ν) (A : ℕ → Finset Site) (N : ℕ) (Q : Finset Site)
    (hA : ∀ i < N, ∀ k < i, Disjoint (A i) (A k)) :
    Layer.cmi ν ∅ ((range N).biUnion A) Q ≤
      ∑ i ∈ range N, Layer.cmi ν ∅ (A i) (Q ∪ (range i).biUnion A) := by
  classical
  rw [← Shift.chain]
  refine sum_le_sum fun i hi => ?_
  rw [empty_union]
  let J := (range i).biUnion A
  have hd : Disjoint (A i) J := (disjoint_biUnion_right _ _ _).mpr fun k hk =>
    hA i (mem_range.mp hi) k (mem_range.mp hk)
  have h := successive ν ∅ J Q (A i)
  have hn := cmi_nonneg (J := ∅) hν hd
  rw [empty_union,swap ν ∅ (J ∪ Q),swap ν ∅ J,swap ν J Q,union_comm J Q] at h
  linarith only [h,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Faint

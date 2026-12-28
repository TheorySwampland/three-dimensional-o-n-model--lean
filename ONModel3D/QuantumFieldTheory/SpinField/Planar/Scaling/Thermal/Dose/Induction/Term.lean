module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Paste

/-! Every proper crossing choice contributes one tree on the whole
label set after joining components at the diameter scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction

open Cumulant Forest Finset MeasureTheory Prediction NonGaussian
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition (Within)
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {T : ℕ → ℝ} {M R K k m : ℕ} {a H U D C c B η L : ℝ}
  {x : I → LatticeBond} {r : I → ℝ} {g : I → I} {q : Choice I} {A : Finset I}

private theorem cross_bound (hR : 0 < R) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hLC : L ≤ C) (h : Low ν T M R m a L)
    (hk : 0 < k) (hη : 0 < η) (hd : Diameter x D)
    (hm : 0 < m) (hi : Fintype.card I = m+1)
    (hr : Near D m x r) (hs : Separated m B η x r g)
    (hn : A.Nonempty) (hA : A.card ≤ m) (hx : ¬Within g A) :
    ∃ t : Cumulant.Tree I, t.Fits A ∧
      |-block ν T M R x A| ≤ payment R a D (fee k η a C) x t A := by
  obtain ⟨t,ht,hb⟩ := h x A hn hA
  obtain ⟨j,hj,hd'⟩ := hs.far (i := t.root) hx
  have hscale := half_near hk hη (hr.1 t.root).1 (hd.half hm hi hr t.root)
  refine ⟨t,ht,pay hR hk hη ha (hL.trans hLC) hd.pos (hscale.trans hd') ht ?_⟩
  rw [abs_neg]
  exact (hb _ ht.1 _ hj).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hL hLC _) (Real.exp_pos _).le) (Real.exp_pos _).le)

theorem term_bound [Nonempty I] (hν : IsFreeBoundaryState betaChi ν)
    (hR : 0 < R) (ha : 0 ≤ a) (hc : 0 < c)
    (hw : ∀ l ≥ k, Cost betaChi (box (4*l)) (box l) (cubeWall (4*l)) c)
    (hC : 1 ≤ C) (hcH : c*H ≤ C) (hU : U ≤ C) (hL : 0 ≤ L) (hLC : L ≤ C)
    (hl : Local ν T M R K k a H) (hu : Single ν T M R K a U) (h : Low ν T M R m a L)
    (hk : 0 < k) (hB : 1 ≤ B) (hb : 64 * (k : ℝ) ≤ B) (hη : 0 < η)
    (hd : Diameter x D) (hm : 0 < m) (hmK : m ≤ K) (hi : Fintype.card I = m+1)
    (hr : Near D m x r) (hs : Separated m B η x r g)
    (hq : q ∈ (choices g (fun _ => True) K).erase (whole I)) :
    ∃ t : Cumulant.Tree I, t.Fits univ ∧
      |term ν T M R K x g q| ≤
        (fee k η a C)^Fintype.card I * t.product R a x univ * mark R a D := by
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  have hf := fee_pos k η a (zero_lt_one.trans_le hC)
  have he := residue hν hR ha hc hw hC hcH hU hl hu hk hB hb hη hd hm hmK hi hr hs q.1
  obtain ⟨v,hv,hb⟩ := paste (q := q) (g := g) (F := fun A => -block ν T M R x A)
    (r := fun _ => D) (x := x) (R := R) (a := a) hf.le hf.le
    (fun A hA => cross_bound hR ha hL hLC h hk hη hd hm hi hr hs
      (q.2.nonempty_of_mem_parts hA) (lower_order hi hne hA) ((mem_choices.mp hq) A hA).2.2)
    he
  obtain ⟨t,ht,hw⟩ := join hR ha hd hv
  refine ⟨t,ht,?_⟩
  rw [max_self] at hb
  rw [mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left hw (pow_nonneg hf.le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction
end

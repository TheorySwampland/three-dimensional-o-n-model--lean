module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Stitch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Total

/-! The prediction at the enclosing wall. The group geometry is
chosen once for each position assignment, before any crossing family
is specified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Cumulant Forest Prediction Finset MeasureTheory Stress.Fixed NonGaussian
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Induction (Diameter fee)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R m k n : ℕ} {x : I → LatticeBond}
  {a W D H U c L B η : ℝ}

def outerCost (m k : ℕ) (B η a W c H U L : ℝ) : ℝ :=
  (1+c) * Induction.count (m+1) *
    (max (fee k η a L) (localCost k B η a W c H U * W))^(m+1)

theorem outerCost_nonneg (m k : ℕ) (B η a W H U : ℝ) (hc : 0 < c) (hL : 0 ≤ L) :
    0 ≤ outerCost m k B η a W c H U L := by
  have hs : 0 ≤ fee k η a L := mul_nonneg hL (Real.exp_pos _).le
  exact mul_nonneg (mul_nonneg (by positivity)
    (zero_le_one.trans (Induction.count_one _))) (pow_nonneg (le_max_of_le_left hs) _)

theorem enclose (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (ha : 0 ≤ a) (hc : 0 < c) (hH : 0 ≤ H) (hU : 0 ≤ U) (hL : 0 ≤ L)
    (hcost : ∀ l ≥ k, Cost betaChi (box (4*l)) (box l) (cubeWall (4*l)) c)
    (hw : Control ν a W) (h : Band k B η D n) (ht : (B+2)^(2*m) * η < 1)
    (hl : Sharp ν T M R m k a H) (hu : Point ν T M R (m+1) U) (hlo : Low ν T M R m a L)
    (hd : Diameter x D) (hm : 0 < m) (hi : Fintype.card I = m+1)
    (q : I → Prop) [DecidablePred q] (flag : Bool) (j : Fin 2) (z : I) :
    ∃ t : Cumulant.Tree I, t.Fits univ ∧
      prediction (body ν T M R (m+1) x q flag j univ z) n ≤
        outerCost m k B η a W c H U L * t.product R a x univ *
          price ν R n (legs q flag univ) := by
  obtain ⟨r,hr⟩ := near_exists hd.pos hm x
  obtain ⟨g,hs⟩ := group_exists hr hm h.one h.pos ht
  have hdn : D ≤ n := (le_mul_of_one_le_left hd.pos.le h.one).trans h.lower
  have hn := h.step.trans_le h.long
  refine total (D := max (fee k η a L) (localCost k B η a W c H U * W))
    (g := g) hν hc (hcost _ h.long) hn hi (fun i => (hd.1 i z).trans hdn) ?_
  intro p hp
  obtain ⟨hp,hn'⟩ := mem_filter.mp hp
  exact stitch hν ha hR h.step h.pos hn hd hdn hm hi hr hs hw hL hlo
    (mem_choices.mp hp) hn' (zero_le_one.trans (localCost_one ..))
    (piece_bound hν hR ha hc hH hU hcost hw h hl hu hd hm hi hr hs p.1 q flag j z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end

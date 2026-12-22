module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Residue

/-! Successive insertions along the open source cone preserve hyperbolicity. Each line ratio has the same positive simple-pole representation as a single insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

open MvPolynomial (affineLineRestriction)
variable {J : Type*} [Fintype J] {N : ℕ+} {i : Fin N}
  {P : MvPolynomial (Axis J N) ℝ} {e w x : Axis J N → ℝ}

def StableAt (i : Fin N) (d : ℕ) (P : MvPolynomial (Axis J N) ℝ) :=
  P.IsHomogeneous d ∧ ∀ e ∈ future J i, P.HyperbolicAt e

theorem StableAt.resolves (h : StableAt i d P) (hd : 0 < d) (he : e ∈ future J i)
    (hw : w ∈ future J i) (x : Axis J N → ℝ) :
    Resolves (affineLineRestriction x e P) (affineLineRestriction x e (dir w P)) := by
  have hp := h.2 _ he
  have hn := line_ne_zero h.1 hp x
  have hl : (affineLineRestriction x e (dir w P)).natDegree <
      (affineLineRestriction x e P).natDegree := by
    rw [h.1.natDegree_affineLineRestriction_eq x e hp.1]
    exact ((dir_homogeneous w h.1).natDegree_affineLineRestriction_le x e).trans_lt (by omega)
  exact Pole.resolve (hp.2 x) hn hl fun a ha => Pole.local_positive hn ha
    (Pole.order h.1 hp x w a) (Pole.positive_line h.1
      (fun _ _ hr ht => h.2 _ (future_add (future_smul hw hr) (future_smul he ht))) x)

theorem StableAt.nonzero (h : StableAt i d P) (hd : 0 < d) (he : e ∈ future J i)
    (hw : w ∈ future J i) : MvPolynomial.eval e (dir w P) ≠ 0 := by
  classical
  let r := affineLineRestriction e w P
  have hs : r.Splits := (h.2 _ hw).2 e
  have hn : r.natDegree ≠ 0 := by
    rw [show r.natDegree = d from h.1.natDegree_affineLineRestriction_eq _ _ (h.2 _ hw).1]
    exact hd.ne'
  have h0 : r.eval 0 ≠ 0 := by unfold r; rw [line_zero];exact (h.2 _ he).1
  have hp : 0 < r.derivative.eval 0 / r.eval 0 := by
    rw [hs.eval_derivative_div_eval_of_ne_zero h0,Finset.sum_multiset_map_count]
    refine Finset.sum_pos (fun a ha => ?_) (Multiset.toFinset_nonempty.mpr (hs.roots_ne_zero hn))
    have ha' := Multiset.mem_toFinset.mp ha
    have hneg : a < 0 := by
      have hv := isRoot_of_mem_roots ha'
      rcases lt_trichotomy a 0 with hl|rfl|hl
      · exact hl
      · exact False.elim (h0 hv)
      · rw [IsRoot.def,show r = affineLineRestriction e w P from rfl,line_eval] at hv
        exact False.elim ((h.2 _ (future_add he (future_smul hw hl))).1 hv)
    exact nsmul_pos (one_div_pos.mpr (sub_pos.mpr hneg)) (Multiset.count_pos.mpr ha').ne'
  have hh := (div_ne_zero_iff.mp hp.ne').1
  rwa [show r = affineLineRestriction e w P from rfl,derivative_line,line_zero] at hh

theorem StableAt.insert (h : StableAt i d P) (hd : 0 < d) (hw : w ∈ future J i) :
    StableAt i (d-1) (dir w P) := by
  refine ⟨dir_homogeneous _ h.1,fun e he => ⟨h.nonzero hd he hw,fun x => ?_⟩⟩
  exact splits_next ((h.2 e he).2 x) (line_ne_zero h.1 (h.2 e he) x) (h.resolves hd he hw x)
    (by intro h0
        have hh := h.1
        have ha := (dir_homogeneous w hh).coeff_affineLineRestriction x e
        rw [h0,coeff_zero] at ha
        exact h.nonzero hd he hw ha.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end

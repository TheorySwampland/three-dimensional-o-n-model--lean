module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor.RealRoots
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor.Row
public import ONModel3D.StatisticalMechanics.LeeYang.Cone
public import ONModel3D.StatisticalMechanics.LeeYang.Beam

/-! Apply the positive-residue comparison to a stable polynomial and to
one of its derivatives. Differentiation in an interior direction preserves
hyperbolicity throughout the original cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor

open LeeYang MvPolynomial
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang

variable {N : ℕ+} {I : Type*} [Fintype I] {b : Fin N} {x u v : Axis I N → ℝ}
  {P : MvPolynomial (Axis I N) ℝ} {d : ℕ}

/-- A single homogeneous approximant at a positive degree. -/
structure Regular (b : Fin N) (d : ℕ) (P : MvPolynomial (Axis I N) ℝ) : Prop where
  pos : 0 < d
  homogeneous : P.IsHomogeneous d
  cone : ∀ w ∈ future I b, P.HyperbolicAt w

theorem Regular.resolves (h : Regular b d P) (hu : u ∈ future I b) (hv : v ∈ future I b)
    (x : Axis I N → ℝ) :
    Pole.Resolves (affineLineRestriction x u P) (affineLineRestriction x u (dir v P)) := by
  have hp := h.cone _ hu
  have hd := h.pos
  have hn := line_ne_zero h.homogeneous hp x
  have hl : (affineLineRestriction x u (dir v P)).natDegree <
      (affineLineRestriction x u P).natDegree := by
    rw [h.homogeneous.natDegree_affineLineRestriction_eq x u hp.1]
    exact ((dir_homogeneous v h.homogeneous).natDegree_affineLineRestriction_le x u).trans_lt
      (by omega)
  exact Pole.resolve (hp.2 x) hn hl fun a ha =>
    Pole.local_positive hn ha (Pole.order h.homogeneous hp x v a)
      (Pole.positive_line h.homogeneous (fun _ _ hs ht =>
        h.cone _ (future_add (future_smul hv hs) (future_smul hu ht))) x)

theorem Regular.eval_dir_ne (h : Regular b d P) (hu : u ∈ future I b) (hv : v ∈ future I b) :
    eval u (dir v P) ≠ 0 := by
  have hp := h.cone _ hv
  have hn : (affineLineRestriction u v P).natDegree ≠ 0 :=
    (h.homogeneous.natDegree_affineLineRestriction_eq u v hp.1).trans_ne h.pos.ne'
  rw [← line_zero _ _ v, ← derivative_line]
  refine derivative_ne_zero (hp.2 u) hn fun t ht => ?_
  rw [line_eval]
  rcases ht.eq_or_lt with he | he
  · rw [← he, zero_smul, add_zero]
    exact (h.cone _ hu).1
  · exact (h.cone _ (future_add hu (future_smul hv he))).1

theorem Regular.dir (h : Regular b d P) (hd : 2 ≤ d) (hv : v ∈ future I b) :
    Regular b (d-1) (LeeYang.dir v P) := by
  refine ⟨by omega, dir_homogeneous _ h.homogeneous, fun u hu => ?_⟩
  have hp := h.cone _ hu
  have hn := h.eval_dir_ne hu hv
  refine ⟨hn, fun x => ?_⟩
  refine numerator_splits (h.resolves hu hv x) (hp.2 x) (line_ne_zero h.homogeneous hp x)
    ?_
  intro he
  exact hn (((dir_homogeneous v h.homogeneous).coeff_affineLineRestriction x u).symm.trans
    (by rw [he, Polynomial.coeff_zero]))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor
end

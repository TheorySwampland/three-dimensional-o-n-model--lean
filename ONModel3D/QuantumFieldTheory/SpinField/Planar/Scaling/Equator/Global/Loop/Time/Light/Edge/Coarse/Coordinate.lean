module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Definition

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse

open Matrix UniqueCFT.Entropy

variable {ι : Type*} [DecidableEq ι] {s u v : Finset ι}

/-- Replace only the digits in the matrix region. -/
def replace (h : s ⊆ u) (b : UniqueCFT.Entropy.Pattern s) (p : UniqueCFT.Entropy.Pattern u) : UniqueCFT.Entropy.Pattern u :=
  (split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset h)).symm (b,Wave.rest s p)

theorem replace_restrict (h : s ⊆ u) (b : UniqueCFT.Entropy.Pattern s) (p : UniqueCFT.Entropy.Pattern u) :
    Wave.restrictBits h (replace h b p) = b :=
  congrArg Prod.fst (Equiv.apply_symm_apply (split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset h))
    (b,Wave.rest s p))

theorem replace_rest (h : s ⊆ u) (b : UniqueCFT.Entropy.Pattern s) (p : UniqueCFT.Entropy.Pattern u) :
    Wave.rest s (replace h b p) = Wave.rest s p :=
  congrArg Prod.snd (Equiv.apply_symm_apply (split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset h))
    (b,Wave.rest s p))

theorem replace_unique (h : s ⊆ u) {b : UniqueCFT.Entropy.Pattern s} {p q : UniqueCFT.Entropy.Pattern u}
    (hb : Wave.restrictBits h q = b) (hq : Wave.rest s q = Wave.rest s p) :
    q = replace h b p :=
  (split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset h)).injective
    (Prod.ext (hb.trans (replace_restrict h b p).symm) (hq.trans (replace_rest h b p).symm))

theorem single_coord (h : s ⊆ u) (a b : UniqueCFT.Entropy.Pattern s)
    (f : EuclideanSpace ℂ (UniqueCFT.Entropy.Pattern u)) (p : UniqueCFT.Entropy.Pattern u) :
    (Wave.onRegion h (Matrix.single a b 1) f).ofLp p =
      if Wave.restrictBits h p = a then f.ofLp (replace h b p) else 0 := by
  classical
  change (Matrix.of (fun v w : UniqueCFT.Entropy.Pattern u => Matrix.single a b (1 : ℂ)
    (Wave.restrictBits h v) (Wave.restrictBits h w) *
    (1 : Matrix (UniqueCFT.Entropy.Pattern (u \ s)) (UniqueCFT.Entropy.Pattern (u \ s)) ℂ) (Wave.rest s v) (Wave.rest s w))
    *ᵥ f.ofLp) p = _
  rw [Matrix.mulVec, dotProduct]
  by_cases hp : Wave.restrictBits h p = a
  · rw [ite_eq_left hp, Finset.sum_eq_single (replace h b p)]
    · simp [Matrix.of_apply,Matrix.single_apply,Matrix.one_apply,hp,replace_restrict,replace_rest]
    · intro q _ hq
      by_cases hb : Wave.restrictBits h q = b
      · have hne : Wave.rest s p ≠ Wave.rest s q := fun he =>
          hq (replace_unique h hb he.symm)
        simp [Matrix.of_apply,Matrix.one_apply,hne]
      · simp [Matrix.of_apply,Matrix.single_apply,Ne.symm hb]
    · simp
  rw [ite_eq_right hp]
  apply Finset.sum_eq_zero
  intro q _
  simp [Matrix.of_apply,Matrix.single_apply,Ne.symm hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse
end

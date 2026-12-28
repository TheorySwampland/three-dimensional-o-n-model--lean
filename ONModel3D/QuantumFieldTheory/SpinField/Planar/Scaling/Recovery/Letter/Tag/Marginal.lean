module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Response

/-! An update which uses only the two designated bits can be
computed by summing out all remaining letters independently in
each child. The equality holds at each spin configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag

open UniqueCFT.Report (Law)

variable {A B I : Type} [Fintype A] [Fintype B]

def marginal (p : Law (A × Bits)) : Law Bits where
  mass b := ∑ a, p.mass (a,b)
  positive b := by
    obtain ⟨a,_⟩ := p.nonempty
    exact Finset.sum_pos (fun i _ => p.positive (i,b)) ⟨a,Finset.mem_univ _⟩
  total := by
    rw [Finset.sum_comm,← Fintype.sum_prod_type]
    exact p.total

theorem marginal_mean (p : Law (A × Bits)) (j : Fin 2) :
    p.mean (mark j) = (marginal p).mean (fun b => sign (b j)) := by
  simp only [Law.mean,marginal,mark,Fintype.sum_prod_type,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem marginal_response (e : Gain) (b p : Law A) (t : ℝ) (u : Fin 2 → ℝ) :
    marginal (e.response b p t u) = e.law t u := by
  ext x
  simp only [marginal,Gain.response,Law.pair,← Finset.sum_mul,Law.total,one_mul]

theorem marginal_bind (p : Law B) (T : B → Law (A × Bits)) :
    marginal (p.bind T) = p.bind (fun b => marginal (T b)) := by
  ext x
  simp only [marginal,Law.bind_mass,Law.mean,Finset.mul_sum]
  rw [Finset.sum_comm]

variable [Fintype I] [DecidableEq I]

theorem array_mean (P : I → Law (A × Bits)) (f : (I → Bits) → ℝ) :
    (Law.array P).mean (fun y => f (fun i => (y i).2)) =
      (Law.array fun i => marginal (P i)).mean f := by
  let e : (I → A × Bits) ≃ (I → A) × (I → Bits) :=
    Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => Bits)
  rw [Law.mean,← e.symm.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  change ∑ x : I → A, (∏ i, (P i).mass (x i,y i)) * f y =
    (∏ i, ∑ a, (P i).mass (a,y i)) * f y
  rw [← Finset.sum_mul,Fintype.prod_sum (fun i a => (P i).mass (a,y i))]

theorem array_bind (P : I → Law (A × Bits)) (K : (I → A × Bits) → Law (B × Bits))
    (T : (I → Bits) → Law Bits)
    (h : ∀ y, marginal (K y) = T (fun i => (y i).2)) :
    marginal ((Law.array P).bind K) = (Law.array fun i => marginal (P i)).bind T := by
  rw [marginal_bind]
  ext b
  simp only [Law.bind_mass,h]
  exact array_mean P (fun y => (T y).mass b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag
end

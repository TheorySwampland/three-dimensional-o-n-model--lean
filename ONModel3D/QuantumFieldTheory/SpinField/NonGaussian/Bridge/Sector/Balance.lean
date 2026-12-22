module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Graph
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Factorial

/-! The charge constraint on an arbitrary finite XY graph. Incoming and outgoing
arrows are grouped by vertex, with the external positive and negative legs
counted on opposite sides. This is the pairing convention of
`large-charge/twotrail.md`, (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector

open StatisticalMechanics.PhaseDiagram XY XY.Current

variable {I E D : Type} [DecidableEq I]

/-- Arrow multiplicity summed over a prescribed endpoint. -/
def tally [Fintype D] (f : D → I) (m : D → ℕ) (i : I) : ℕ :=
  ∑ d with f d = i, m d

theorem tally_add_single [Fintype D] [DecidableEq D] (f : D → I) (m : D → ℕ) (d : D) :
    tally f (m + Pi.single d 1) = tally f m + Pi.single (f d) 1 := by
  funext i
  simp only [tally,Pi.add_apply,Finset.sum_add_distrib]
  apply congrArg (_ + ·)
  by_cases h : f d = i
  · subst i
    have hd : d ∈ Finset.univ.filter (fun e => f e = f d) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    rw [Finset.sum_eq_single_of_mem d hd,
      Pi.single_eq_same,Pi.single_eq_same]
    exact fun _ _ hne => Pi.single_eq_of_ne hne _
  · rw [Pi.single_eq_of_ne (Ne.symm h)]
    exact Finset.sum_eq_zero fun j hj =>
      Pi.single_eq_of_ne (fun he : j = d => h (he ▸ (Finset.mem_filter.mp hj).2)) _

variable [Fintype I]

theorem prod_tally [Fintype D] {M : Type*} [CommMonoid M] (z : I → M)
    (f : D → I) (m : D → ℕ) :
    (∏ d, z (f d) ^ m d) = ∏ i, z i ^ tally f m i := by
  rw [← Finset.prod_fiberwise Finset.univ f]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tally,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]

private theorem evaluation_single (p : I → ℕ) (i : I) (z : Circle) :
    monomial evaluation p (Pi.mulSingle i z) = z ^ p i := by
  rw [monomial_apply,Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · change (Pi.mulSingle i z : I → Circle) i ^ p i = _
    rw [Pi.mulSingle_eq_same]
  · intro j _ hj
    change (Pi.mulSingle i z : I → Circle) j ^ p j = 1
    rw [Pi.mulSingle_eq_of_ne hj,one_pow]

theorem evaluation_injective :
    Function.Injective (monomial (evaluation (I := I))) := by
  intro p n h
  funext i
  by_contra hne
  let k : ℤ := (p i : ℤ) - n i
  have hk : k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  let z := Circle.exp (Real.pi / (k : ℝ))
  have hz := DFunLike.congr_fun h (Pi.mulSingle i z)
  rw [evaluation_single,evaluation_single] at hz
  have he : z ^ k = 1 := by
    rw [show k = (p i : ℤ) - n i from rfl,zpow_natCast_sub_natCast,hz,div_self']
  unfold z at he
  rw [← Circle.exp_intCast_mul,mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hk)] at he
  exact Circle.exp_pi_ne_one he

variable [Fintype E] (g : Graph I E)

theorem arrow_monomial (m : Arrow E → ℕ) :
    monomial (direction g.charge) m =
      monomial evaluation (tally g.head m) / monomial evaluation (tally g.tail m) := by
  simp only [monomial,g.direction_eq,div_pow,Finset.prod_div_distrib]
  rw [prod_tally evaluation g.head m,prod_tally evaluation g.tail m]

/-- At a nonzero current the total number of incoming half-edges equals the
number of outgoing half-edges, including all labeled external legs. -/
theorem balanced_iff (p n : I → ℕ) (m : Arrow E → ℕ) :
    (monomial evaluation p / monomial evaluation n) * monomial (direction g.charge) m = 1 ↔
      p + tally g.head m = n + tally g.tail m := by
  rw [arrow_monomial,div_mul_div_comm,← monomial_mul,← monomial_mul,div_eq_one]
  exact evaluation_injective.eq_iff

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector
end

module

public import ONModel3D.StatisticalMechanics.LeeYang.Topology
public import ONModel3D.StatisticalMechanics.LeeYang.Multiplicity

/-! Move strict hyperbolicity through a connected set of nonvanishing
directions, continuity/cone-heat.md, lines 28–47. Minimal multiplicity
in every hyperbolic direction transfers simplicity at nonzero points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

open MvPolynomial

variable {ι : Type*} {d : ℕ} {P Q : MvPolynomial ι ℝ} {e x v : ι → ℝ}

theorem line_shift (P : MvPolynomial ι ℝ) (x e : ι → ℝ) (r : ℝ) :
    affineLineRestriction (x + r • e) e P =
      (affineLineRestriction x e P).comp (Polynomial.C 1 * Polynomial.X + Polynomial.C r) := by
  apply Polynomial.funext
  intro t
  simp only [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,one_mul,line_eval,add_smul,add_assoc,add_comm (r • e)]

theorem multiplicity_shift (P : MvPolynomial ι ℝ) (x e : ι → ℝ) (r : ℝ) :
    (affineLineRestriction (x + r • e) e P).rootMultiplicity 0 =
      (affineLineRestriction x e P).rootMultiplicity r := by
  rw [line_shift,Polynomial.rootMultiplicity_comp_C_mul_X_add_C _ _ _ _ isUnit_one,
    mul_zero,zero_add]

theorem not_parallel_of_zero (hP : P.IsHomogeneous d) (he : eval e P ≠ 0)
    (hx : x ≠ 0) (hz : eval x P = 0) : ∀ r : ℝ, x ≠ r • e := by
  rintro r rfl
  have hr : r ≠ 0 := fun h => hx (by rw [h,zero_smul])
  rw [hP.eval_smul] at hz
  exact mul_ne_zero (pow_ne_zero _ hr) he hz

theorem Strict.transfer (hs : Strict P e) (hP : P.IsHomogeneous d)
    (hv : P.HyperbolicAt v) : Strict P v := by
  classical
  refine ⟨hv,fun x hx => Multiset.nodup_iff_count_le_one.mpr fun r => ?_⟩
  rw [Polynomial.count_roots,← multiplicity_shift]
  have hn : x + r • v ≠ 0 := fun h => hx (-r) (by rw [neg_smul,← eq_neg_iff_add_eq_zero.mpr h])
  by_cases hz : eval (x + r • v) P = 0
  · have hu := hs.2 _ (not_parallel_of_zero hP hs.1.1 hn hz)
    rw [multiplicity_eq hP hv hs.1,← Polynomial.count_roots]
    exact Multiset.nodup_iff_count_le_one.mp hu 0
  · have hu : ¬(affineLineRestriction (x + r • v) v P).IsRoot 0 := by
      rw [Polynomial.IsRoot,line_zero]
      exact hz
    rw [Polynomial.rootMultiplicity_eq_zero hu]
    exact Nat.zero_le _

variable [Fintype ι]

theorem Strict.move (hs : Strict P e) (hd : 0 < d) (hP : P.IsHomogeneous d)
    {S : Set (ι → ℝ)} (hc : IsPreconnected S) (hn : ∀ x ∈ S, eval x P ≠ 0)
    (he : e ∈ S) (hv : v ∈ S) : Strict P v := by
  let _ := isPreconnected_iff_preconnectedSpace.mp hc
  let U : Set S := {s | P.HyperbolicAt s.val}
  have hF : Continuous (fun p : S × (ι → ℝ) => eval p.2 P) := P.continuous_eval.comp continuous_snd
  have ho : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr (fun a ha => ?_)
    exact (eventually_strict (F := fun _ : S => P) (a := a) hd (fun _ => hP) hF
      continuous_subtypeVal (hs.transfer hP ha)).mono fun _ h => h.1
  have hcl : IsClosed U := by
    refine isClosed_iff_frequently.mpr fun a ha => ?_
    exact hyperbolic_of_frequently (F := fun _ : S => P) (a := a) (fun _ => hP) hF
      continuous_subtypeVal (hn _ a.property) ha
  have heq := IsClopen.eq_univ (show IsClopen U from ⟨hcl,ho⟩) ⟨⟨e,he⟩,hs.1⟩
  apply hs.transfer hP
  exact (show (⟨v,hv⟩ : S) ∈ U from heq.symm ▸ Set.mem_univ _)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end

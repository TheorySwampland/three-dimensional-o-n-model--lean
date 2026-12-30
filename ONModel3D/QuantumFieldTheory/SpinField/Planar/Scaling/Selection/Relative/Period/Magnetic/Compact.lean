module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Linear.Truncate

/-! The constraint on a scalar representative is closed in the
product of the directional readings and the coefficients. Both
sides use only finite data at a fixed jet order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Terminal Selection.Valuation Selection.Projection Extension PowerSeries
open UniqueCFT.Rigidity.Arc (Jet)

variable {ι α : Type} [Fintype ι]

def words (y : List ι → ℂ) : Observation ι (List ι) where
  seed := y
  shift u i := u ++ [i]
  row _ := []

/-- All observations reached from one label form its word table. -/
theorem lift_words (T : Observation ι α) (z : α) (a : Arc ι) :
    (words (fun w => T.seed (w.foldl T.shift z))).lift a [] = T.lift a z := by
  let U := words fun w => T.seed (w.foldl T.shift z)
  have h : U.Controlled a (fun w => T.lift a (w.foldl T.shift z)) := by
    refine ⟨fun w => (T.controlled a).1 _,fun w => ?_⟩
    rw [(T.controlled a).2]
    simp only [U,words,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact congrFun ((U.controlled a).unique h) []

private theorem continuous_word (a : Arc ι) (n : ℕ) (v : List ι) :
    Continuous fun y : List ι → ℂ => coeff n ((words y).lift a v) := by
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    cases n with
    | zero =>
      simp_rw [coeff_zero_eq_constantCoeff_apply,fun y => ((words y).controlled a).1 v]
      exact (continuous_apply v : Continuous (fun y : List ι → ℂ => y v))
    | succ n =>
      have hn : (n:ℂ)+1 ≠ 0 := by
        rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hh (y : List ι → ℂ) : coeff (n+1) ((words y).lift a v) =
          coeff n (derivative ((words y).lift a v)) / ((n:ℂ)+1) := by
        rw [coeff_derivative,mul_div_cancel_right₀ _ hn]
      simp_rw [hh]
      apply Continuous.div_const
      simp_rw [fun y => ((words y).controlled a).2 v,map_sum,coeff_mul]
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun d hd => ?_
      have h : d.1+d.2 = n := Finset.mem_antidiagonal.mp hd
      exact (ih d.1 (by omega) (v ++ [i])).mul continuous_const

private theorem continuous_arc {X : Type*} [TopologicalSpace X] {p : X → Formal ι}
    (hp : ∀ d, Continuous fun x => MvPowerSeries.coeff d (p x))
    {a : Arc ι} (ha : IsLocalHom a) (n : ℕ) :
    Continuous fun x => coeff n (a (p x)) := by
  have := readJet_local n
  have hl : IsLocalHom ((readJet n).comp a) :=
    ⟨fun x hx => isUnit_of_map_unit a x (isUnit_of_map_unit (readJet n) _ hx)⟩
  let q := (coeff n).comp a.toLinearMap
  have h (x : X) : coeff n (a (p x)) = ∑ d ∈ Jet.box ι n,
      (q.comp (MvPowerSeries.monomial d)) (MvPowerSeries.coeff d (p x)) := by
    have hc : reduction n (a (cut n (p x))) = reduction n (a (p x)) :=
      read_cut le_rfl _ _ hl
    rw [← Linear.same_coeff hc le_rfl,cut,map_sum,map_sum]
    rfl
  simp_rw [h]
  exact continuous_finsetSum _ fun d _ =>
    (q.comp (MvPowerSeries.monomial d)).continuous_of_finiteDimensional.comp (hp d)

theorem closed_agrees {X : Type*} [TopologicalSpace X] (F : ι → Formal ι)
    (p : X → Formal ι) (hp : ∀ d, Continuous fun x => MvPowerSeries.coeff d (p x)) :
    IsClosed {v : (List ι → ℂ) × X | Agrees F (words v.1) [] (p v.2)} := by
  simp only [Agrees,Set.ofPred_forall]
  refine isClosed_iInter fun a => isClosed_iInter fun ha => isClosed_iInter fun n =>
    isClosed_iInter fun _ => ?_
  exact isClosed_eq ((continuous_word a n []).comp continuous_fst)
    ((continuous_arc hp ha n).comp continuous_snd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end

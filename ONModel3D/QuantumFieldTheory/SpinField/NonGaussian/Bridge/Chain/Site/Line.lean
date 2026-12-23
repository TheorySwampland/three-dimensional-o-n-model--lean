module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Mass

/-! Every mark on a path is inserted into each of its gaps once. Repeated insertion gives the ordered expansion of a product of times on one path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {q r : I → ℝ} {F : Reading I} {k m : Kernel I}

/-- The path from c through the sites of L in order to e. -/
def line (c : I) (L : List I) (e : I) : List (I × I) := match L with
  | [] => [(c,e)]
  | y :: L => (c,y) :: line y L e

/-- The operator of this path. -/
def lineKernel (c : I) (L : List I) (e : I) : Kernel I := match L with
  | [] => bare g c e
  | y :: L => cat (bare g c y) (lineKernel y L e)

theorem line_run (c : I) (L : List I) (e : I) :
    act (lineKernel g c L e) (Z g) = run g (line c L e) := by
  induction L generalizing c with
  | nil => rfl
  | cons y L ih => rw [lineKernel,act_cat _ _ (measurable_Z g),ih,line,run]

omit [DecidableEq I] in
theorem spent_add (φ : I → ℝ) {s : I → ℝ} (hr : r ≤ q) (hs : s ≤ r) :
    spent φ q s = spent φ q r + spent φ r s := Marks.lag_add _ hr hs

/-- A time on two consecutive paths is spent on the first or on the second one. -/
theorem time_cat (φ : I → ℝ) (k m : Kernel I) (hF : Measurable F) (hq : 0 ≤ q)
    {H : Reading I} (hH : ∀ r, 0 ≤ r → r ≤ q → act m (fun s => spent φ r s * F s) r = H r) :
    act (cat k m) (fun s => spent φ q s * F s) q =
      act k (fun r => spent φ q r * act m F r) q + act k H q := by
  have hm : Measurable (act m F) := measurable_act m hF
  have h₁ : Measurable fun s => spent φ q s * F s := (measurable_spent φ q).mul hF
  have h₂ : Measurable fun r => spent φ q r * act m F r := (measurable_spent φ q).mul hm
  rw [act_cat _ _ h₁,← act_add _ h₂]
  refine Marks.congr k hq fun r hr hu => ?_
  rw [← hH r hr hu,← act_scale m hF,← act_add m (hF.const_mul _)]
  exact Marks.congr m hr fun s _ hs => by rw [← add_mul,spent_add φ hu hs]

theorem bare_lag (c e : I) (φ : I → ℝ) (hF : Measurable F) (q : I → ℝ) :
    act (bare g c e) (fun s => spent φ q s * F s) q =
      ∑ z, ENNReal.ofReal (φ z) * act (bare g c z) (act (bare g z e) F) q := by
  rw [← act_both g c e,← arm_lag g (spot c) φ (spot e) hF,act_arm g _ _ _ hF]
  exact Finset.sum_congr rfl fun z _ => by rw [act_both,act_both]

/-- A new mark enters every gap of the path once. -/
theorem line_lag (c : I) (L : List I) (e : I) (φ : I → ℝ) (hF : Measurable F) (hq : 0 ≤ q) :
    act (lineKernel g c L e) (fun s => spent φ q s * F s) q =
      ∑ z, ENNReal.ofReal (φ z) *
        ((List.permutations'Aux z L).map fun L' => act (lineKernel g c L' e) F q).sum := by
  induction L generalizing c q with
  | nil =>
    rw [lineKernel,bare_lag g c e φ hF]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [List.permutations'Aux,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      lineKernel,act_cat _ _ hF]
  | cons y L ih =>
    rw [lineKernel,time_cat φ _ _ hF hq fun r hr _ => ih y hr,
      bare_lag g c y φ (measurable_act _ hF)]
    have hl (z : I) (S : List (List I)) : act (bare g c y) (fun r =>
        (S.map fun L' => act (lineKernel g y L' e) F r).sum) q =
          (S.map fun L' => act (bare g c y) (act (lineKernel g y L' e) F) q).sum := by
      induction S with
      | nil => simpa using Marks.act_zero (bare g c y) q
      | cons L' S hS =>
        simp only [List.map_cons,List.sum_cons]
        rw [act_add _ (measurable_act _ hF),hS]
    have hs (S : List (List I)) : Measurable fun r =>
        (S.map fun L' => act (lineKernel g y L' e) F r).sum := by
      induction S with
      | nil => simp
      | cons L' S hS =>
        simp only [List.map_cons,List.sum_cons]
        exact (measurable_act _ hF).add hS
    rw [Marks.act_sum _ Finset.univ (f := fun z r => ENNReal.ofReal (φ z) *
      ((List.permutations'Aux z L).map fun L' => act (lineKernel g y L' e) F r).sum)
      fun z _ => (hs _).const_mul _,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [act_scale _ (hs _),hl z,← mul_add]
    simp only [List.permutations'Aux,List.map_cons,List.map_map,List.sum_cons,Function.comp_def,
      lineKernel,act_cat _ _ hF]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end

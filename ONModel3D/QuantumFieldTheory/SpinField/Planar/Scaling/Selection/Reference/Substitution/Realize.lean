module

public import UniqueCFT.Analysis.Rigidity.Approx.TaylorEval
public import UniqueCFT.Analysis.Rigidity.Approx.RealizeInjective

/-! Identify real analytic germs on finite products before passing to formal substitution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution

open Filter Finset MvPowerSeries
open UniqueCFT.Rigidity.Approx
open scoped Topology

variable {ι : Type} [Fintype ι]
    {p q : MvPowerSeries ι ℝ} {f g : (ι → ℝ) → ℝ}

/-- A real coordinate series read as an absolutely convergent complex
series on a real neighbourhood. -/
structure Realizes (p : MvPowerSeries ι ℝ) (f : (ι → ℝ) → ℝ) : Prop where
  converges : Conv (MvPowerSeries.map (algebraMap ℝ ℂ) p)
  germ : ∀ᶠ x in 𝓝 (0 : ι → ℝ),
    UniqueCFT.Rigidity.Approx.eval (MvPowerSeries.map (algebraMap ℝ ℂ) p) x = (f x : ℂ)

theorem Realizes.unique (h : Realizes p f) (k : Realizes q f) : p = q := by
  have he := h.converges.eval_injective k.converges
    (h.germ.and k.germ |>.mono fun _ hx => hx.1.trans hx.2.symm)
  ext d
  have hd := congrArg (coeff d) he
  rw [coeff_map,coeff_map] at hd
  exact Complex.ofReal_injective hd

theorem Realizes.const (c : ℝ) : Realizes (C c) (fun _ : ι → ℝ => c) := by
  constructor
  · rw [map_C]
    exact Conv.C _
  rw [map_C]
  exact Eventually.of_forall fun x => eval_C _ _

theorem Realizes.add (h : Realizes p f) (k : Realizes q g) :
    Realizes (p+q) (fun x => f x + g x) := by
  constructor
  · rw [map_add]
    exact h.converges.add k.converges
  rw [map_add]
  filter_upwards [h.converges.eval_add k.converges,h.germ,k.germ] with x hs hf hg
  rw [hs,Pi.add_apply,hf,hg,Complex.ofReal_add]

theorem Realizes.mul (h : Realizes p f) (k : Realizes q g) :
    Realizes (p*q) (fun x => f x * g x) := by
  constructor
  · rw [map_mul]
    exact h.converges.mul k.converges
  rw [map_mul]
  filter_upwards [h.converges.eval_mul k.converges,h.germ,k.germ] with x hs hf hg
  rw [hs,Pi.mul_apply,hf,hg,Complex.ofReal_mul]

variable {J : Type*} {P : J → MvPowerSeries ι ℝ} {F : J → (ι → ℝ) → ℝ}

theorem Realizes.sum (s : Finset J) (h : ∀ i ∈ s, Realizes (P i) (F i)) :
    Realizes (∑ i ∈ s, P i) (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Realizes.const (ι := ι) 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Realizes.prod (s : Finset J) (h : ∀ i ∈ s, Realizes (P i) (F i)) :
    Realizes (∏ i ∈ s, P i) (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Realizes.const (ι := ι) 1)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h _ (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem realizes [DecidableEq ι] {P : FormalMultilinearSeries ℝ (ι → ℝ) ℝ}
    (h : HasFPowerSeriesAt f P 0) : Realizes (taylor P) f := by
  obtain ⟨r,hr⟩ := h
  have hc := conv_of_radius P (hr.r_pos.trans_le hr.r_le)
  refine ⟨hc,?_⟩
  filter_upwards [hc.homogeneous,hr.hasFPowerSeriesAt.eventually_hasSum] with x hx he
  rw [zero_add] at he
  simp only [diagonal_level] at hx
  exact hx.unique (Complex.hasSum_ofReal.mpr he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution
end

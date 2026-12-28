module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Dilation

/-! Equivalence of the coefficient congruence and agreement of all
fixed truncations at moving arguments. For the converse, test the
degree n at radius w^(N+1). Lower degrees already have all powers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Asymptotics Finset Meet
open scoped Topology

variable {ι κ E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {k : Filter κ}
  {p q : Family ι E F} {w : ι → ℝ} {N n : ℕ} {t : κ → ι} {y : κ → E}

theorem Dilation.moving
    (h : (fun z : ι × E => p z.1 n (fun _ => z.2)) =O[l ×ˢ ⊤]
      fun z => w z.1 ^ N * ‖z.2‖ ^ n)
    (ht : Tendsto t k l) (hy : Tendsto y k (𝓝 0)) :
    term (p ∘ t) n y =O[k] fun z => w (t z) ^ N := by
  have hty : Tendsto (fun z => (t z, y z)) k (l ×ˢ ⊤) := ht.prodMk tendsto_top
  refine (h.comp_tendsto hty).trans ?_
  simpa only [Function.comp_def, pow_zero, mul_one] using!
    (isBigO_refl (fun z => w (t z) ^ N) k).mul (norm_power hy (Nat.zero_le n))

theorem Close.evaluate (h : Close l w p q) (ht : Tendsto t k l) (hy : Tendsto y k (𝓝 0))
    (m N : ℕ) : (fun z => jet (p ∘ t) m y z - jet (q ∘ t) m y z)
      =O[k] fun z => w (t z) ^ N := by
  simp only [jet_eq_sum, ← sum_sub_distrib]
  refine IsBigO.fun_sum (A := fun i z => term (p ∘ t) i y z - term (q ∘ t) i y z) ?_
  exact fun i _ => Dilation.moving (p := p-q) (h i N) ht hy

theorem Close.of_evaluation (hw : Tendsto w l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < w i)
    (he : ∀ y : ι × E → E, Tendsto y (l ×ˢ ⊤) (𝓝 0) → ∀ m N : ℕ,
      (fun z => jet (p ∘ Prod.fst) m y z - jet (q ∘ Prod.fst) m y z)
        =O[l ×ˢ ⊤] error y (w ∘ Prod.fst) m N) :
    Close l w p q := by
  intro m N
  induction m using Nat.strong_induction_on generalizing N with
  | _ m ih =>
    let a := fun i => w i ^ (N+1)
    let y : ι × E → E := Dilation.ray a
    let M := (N+1)*(m+1)
    have ha : Tendsto a l (𝓝 0) := by
      simpa only [zero_pow (Nat.succ_ne_zero N)] using hw.pow (N+1)
    have hy : Tendsto y (l ×ˢ ⊤) (𝓝 0) :=
      (Dilation.size a).trans_tendsto (ha.comp tendsto_fst)
    have hu : (fun z : ι × E => ∑ i ∈ range m, term ((p-q) ∘ Prod.fst) i y z)
        =O[l ×ˢ ⊤] fun z => a z.1 ^ (m+1) := by
      refine IsBigO.fun_sum (A := fun i => term ((p-q) ∘ Prod.fst) i y) ?_
      intro i hi
      simpa only [M, a, pow_mul] using
        Dilation.moving (p := p-q) (w := w) (N := M) (ih i (mem_range.mp hi) M)
          tendsto_fst hy
    have hd : error y (w ∘ Prod.fst) m M =O[l ×ˢ ⊤] fun z => a z.1 ^ (m+1) := by
      unfold error
      refine IsBigO.add ((Dilation.size a).norm_left.pow (m+1)) ?_
      simp only [M, a, pow_mul, Function.comp_apply]
      exact isBigO_refl _ _
    have ht : term ((p-q) ∘ Prod.fst) m y =O[l ×ˢ ⊤] fun z => a z.1 ^ (m+1) := by
      refine (((he y hy m M).trans hd).sub hu).congr_left fun z => ?_
      rw [jet_eq_sum, jet_eq_sum, ← sum_sub_distrib, sum_range_succ]
      change (∑ i ∈ range m, term ((p-q) ∘ Prod.fst) i y z) + term ((p-q) ∘ Prod.fst) m y z - _ = _
      rw [add_sub_cancel_left]
    have hs := Dilation.scale (p := p-q) (a := a)
      (hp.mono fun _ hi => pow_pos hi _) ht
    have hr := norm_power hw (Nat.le_succ N)
    simp only [← norm_pow, isBigO_norm_left, isBigO_norm_right] at hr
    exact hs.trans ((hr.comp_tendsto tendsto_fst).mul (isBigO_refl (fun z : ι × E => ‖z.2‖ ^ m) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Evaluation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Uniform

/-! The same secant works for all test displacements, also after
reindexing the actual visits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {a : Filter κ}
    {w : ι → ℝ} {φ : Family ι X E} {u : Family ι X X} {y : κ → X} {t : κ → ι}

theorem fold_comp (u : Family ι X X) (t : κ → ι) (n : ℕ)
    (p : Family ι X (X [×n+2]→L[ℝ] E)) :
    (fold u n p) ∘ t = fold (u ∘ t) n (p ∘ t) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (contract u p)

theorem increment_comp (φ : Family ι X E) (u : Family ι X X) (n : ℕ) (t : κ → ι) :
    (increment φ u n) ∘ t = increment (φ ∘ t) (u ∘ t) n := by
  have he : finiteSum (coefficient φ u) n ∘ t =
      finiteSum (coefficient (φ ∘ t) (u ∘ t)) n := by
    funext i k
    simp only [Function.comp_apply, finiteSum]
    refine sum_congr rfl fun j _ => ?_
    exact congrArg (fun q : Family κ X (X →L[ℝ] X →L[ℝ] E) => q i k)
      (fold_comp u t j (fun s => (φ s).changeOriginSeries (j+2)))
  change Series.apply (derivative (φ ∘ t) +
    Series.apply (finiteSum (coefficient φ u) n ∘ t) (u ∘ t)) (u ∘ t) = _
  rw [he]
  rfl

theorem Represents.jet_error {p : Family ι X E} {q : ℕ → Family ι X E}
    (h : Represents l w p q) (ht : Tendsto t a l) (hy : Tendsto y a (𝓝 0)) (m N : ℕ) :
    ∀ᶠ n in atTop, (fun z => jet (p ∘ t) m y z - jet (q n ∘ t) m y z)
      =O[a] fun z => w (t z) ^ N := by
  filter_upwards [(eventually_all_finset (range (m+1))).mpr fun i _ => h i N] with n hn
  simp only [jet_eq_sum, ← sum_sub_distrib]
  refine IsBigO.fun_sum (A := fun i z => term (p ∘ t) i y z - term (q n ∘ t) i y z) ?_
  exact fun i hi => Dilation.moving (p := p-q n) (hn i hi) ht hy

theorem evaluate [CompleteSpace E] (hφ : BoundedCoeff l φ) (hu : BoundedCoeff l u)
    (h₀ : (fun s => origin (u s)) =O[l] w) (hw : Tendsto w l (𝓝 0))
    (hn : ∀ᶠ s in l, 0 ≤ w s) (ht : Tendsto t a l) (hy : Tendsto y a (𝓝 0)) (m N : ℕ) :
    ∀ᶠ n in atTop, (fun z => jet (Series.apply (slope φ u w) u ∘ t) m y z -
      translated (φ ∘ t) (u ∘ t) m n y z) =O[a] error y (w ∘ t) m N := by
  have hs : Small a y (w ∘ t) := ⟨hy, hw.comp ht, ht.eventually hn⟩
  have hp := represents_increment hφ (Order.one hu h₀) hw
  have hr := increment_error (bounded_reindex hφ ht) (bounded_reindex hu ht)
    (h₀.comp_tendsto ht) hs m N
  filter_upwards [hp.jet_error ht hy m N, hr] with n hi hj
  rw [increment_comp] at hi
  exact (((hi.trans (hs.speed_power m N)).add hj).congr_left fun _ => sub_add_sub_cancel _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant

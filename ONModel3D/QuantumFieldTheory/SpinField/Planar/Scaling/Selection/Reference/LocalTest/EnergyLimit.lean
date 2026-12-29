module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Boltzmann

/-! Products with growing ranges pass to the limit for each exponential coefficient separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk}
    {u : ℕ → Density ι e} {w : Density ι e}

/- Limits of every finite product obtained from local formal perturbations. -/
omit [DecidableEq ι] in
theorem boltzmann_limit (e : Estimates hk)
    (h : ℕ → (ι →₀ ℕ) → regular hk) (h0 : ∀ n, h n 0 = 0)
    (k : (ι →₀ ℕ) → regular hk) (k0 : k 0 = 0)
    (hh : ∀ d, Strong hk (fun n => h n d) (k d)) :
    ∀ d, Strong hk (fun n => (boltzmann e (h n) (h0 n)).entry d)
      ((boltzmann e k k0).entry d) := by
  let a : Option ℕ → (ι →₀ ℕ) → regular hk := fun n => n.elim k h
  have ha : ∀ n, a n 0 = 0 := by
    rintro (_|n)
    · exact k0
    exact h0 n
  let P := fun (_ : ι →₀ ℕ) (x : Option ℕ → regular hk) => Strong hk (x ∘ some) (x none)
  exact boltzmann_induction e a ha P (Strong.fixed _) (fun _ => Strong.fixed _)
    (fun _ _ _ hx hy => Strong.plus hx hy)
    (fun _ _ _ _ hx hy => Strong.product hx hy)
    (fun _ c _ hx => Strong.scaled hx c) hh

omit [DecidableEq ι] in
theorem Strong.finite {I : Type*} (s : Finset I) {g : I → regular hk}
    {f : I → ℕ → regular hk}
    (h : ∀ i ∈ s, Strong hk (f i) (g i)) :
    Strong hk (fun n => ∑ i ∈ s, f i n) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Strong.fixed _
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).plus (ih fun i hi => h i (mem_insert_of_mem hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end

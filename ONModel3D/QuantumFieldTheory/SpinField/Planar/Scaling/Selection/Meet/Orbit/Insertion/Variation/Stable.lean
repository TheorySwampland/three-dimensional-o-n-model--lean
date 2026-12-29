module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Stable.Definition

/-! Finite coefficient convolution preserves rapid variation when both
factors are observed at the same moving insertion point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {f g : ℕ → Site → regular hk}

namespace Stable

variable {α : Type*}

theorem fixed {u : ℕ → regular hk} {v : regular hk} (h : Close u (fun _ => v)) :
    Stable (fun n _ => u n) := by
  refine ⟨fun _ => h.moderate (Moderate.const _),fun _ => Close.trans (g := fun _ => v) ?_ h.symm⟩
  intro p hp d
  have hs := (h p hp d).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun n =>
    mul_nonneg (zero_le_one.trans (weight_one d n)) (moment_nonneg ..)) (fun n => ?_) hs
  apply mul_le_mul_of_nonneg_right _ (moment_nonneg ..)
  unfold weight
  exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _

theorem product (hf : Stable f) (hg : Stable g) :
    Stable (fun n x => times (f n x) (g n x)) :=
  ⟨fun x => (hf.bound x).product (hg.bound x),fun x =>
    (hf.changes x).product (hg.changes x) (hf.next x) (hg.next x)⟩

theorem add (hf : Stable f) (hg : Stable g) : Stable (fun n x => f n x + g n x) :=
  ⟨fun x => (hf.bound x).add (hg.bound x),fun x => (hf.changes x).add (hg.changes x)⟩

theorem sub (hf : Stable f) (hg : Stable g) : Stable (fun n x => f n x - g n x) :=
  ⟨fun x => (hf.bound x).sub (hg.bound x),fun x => (hf.changes x).sub (hg.changes x)⟩

theorem sum (I : Finset α) (u : α → ℕ → Site → regular hk) (h : ∀ a ∈ I, Stable (u a)) :
    Stable (fun n x => ∑ a ∈ I, u a n x) := by
  constructor
  · exact fun x => Moderate.sum I (fun a n => u a n (x n)) fun a ha => (h a ha).bound x
  exact fun x => Close.sum I (fun a n => u a (n+1) (x n)) (fun a n => u a n (x n))
    fun a ha => (h a ha).changes x

private theorem equal {u v : ℕ → regular hk} (h : ∀ᶠ n in atTop, u n = v n) :
    Close u v := by
  intro p hp d
  refine ((Close.refl v p hp d)).of_norm_bounded_eventually_nat ?_
  filter_upwards [h] with n hn
  simp only [Pi.sub_apply,hn,sub_self,moment_zero hk,mul_zero,norm_zero,le_refl]

theorem congr (hf : Stable f) (h : ∀ᶠ n in atTop, ∀ x, f n x = g n x) : Stable g := by
  have he (x : ℕ → Site) : Close (fun n => g n (x n)) (fun n => f n (x n)) :=
    equal (h.mono fun n hn => (hn (x n)).symm)
  refine ⟨fun x => (he x).moderate (hf.bound x),fun x => ?_⟩
  have ht : Close (fun n => g (n+1) (x n)) (fun n => f (n+1) (x n)) := by
    apply equal
    filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with n hn
    exact (hn (x n)).symm
  exact ht.trans ((hf.changes x).trans (he x).symm)

variable {ι : Type*} [DecidableEq ι]

theorem convolve {u v : ℕ → Site → Row ι hk}
    (hu : ∀ a, Stable (fun n x => u n x a)) (hv : ∀ a, Stable (fun n x => v n x a))
    (d : ι →₀ ℕ) :
    Stable (fun n x => Insertion.convolve (u n x) (v n x) d) :=
  sum (antidiagonal d) (fun a n x => times (u n x a.1) (v n x a.2))
    (fun a _ => (hu a.1).product (hv a.2))

end Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

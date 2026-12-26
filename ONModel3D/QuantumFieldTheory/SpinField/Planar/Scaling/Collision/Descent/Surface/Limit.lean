module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Cluster.Limit

/-! The two inequalities survive a simultaneous limit of the direct
and reversed tables. When the short edge vanishes in both, they give
the neutral factorization of the direct table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface

open Filter Stable
open scoped Topology

section Limit

variable {ι : Type*} {L : Filter ι} {F G : ι → Data Bool} {A B : Data Bool}

private theorem entry_limit (hf : ∀ p n, Tendsto (fun a => F a p n) L (𝓝 (A p n)))
    (i j k l : ℕ) : Tendsto (fun a => entry (F a) i j k l) L (𝓝 (entry A i j k l)) :=
  (Complex.continuous_re.tendsto _).comp (hf (row i j) (row k l))

private theorem error_limit (hf : ∀ p n, Tendsto (fun a => F a p n) L (𝓝 (A p n)))
    (m n : ℕ) : Tendsto (fun a => error (F a) m n) L (𝓝 (error A m n)) :=
  (((Complex.continuous_re.tendsto _).comp (hf [false] [false])).const_mul
    ((n : ℝ) * m)).mul (entry_limit hf m (n - 1) n (m - 1))

theorem of_tendsto [L.NeBot] (ha : ∀ᶠ a in L, Surface (F a) (G a))
    (hf : ∀ p n, Tendsto (fun a => F a p n) L (𝓝 (A p n)))
    (hg : ∀ p n, Tendsto (fun a => G a p n) L (𝓝 (B p n))) : Surface A B where
  direct := Result.of_tendsto (ha.mono fun _ h => h.direct) hf
  reverse := Result.of_tendsto (ha.mono fun _ h => h.reverse) hg
  mirror p n := tendsto_nhds_unique_of_eventuallyEq (hf p n) (hf n p)
    (ha.mono fun _ h => h.mirror p n)
  upper m n := le_of_tendsto_of_tendsto (entry_limit hf m n n m)
    (((entry_limit hf m 0 0 m).mul (entry_limit hf 0 n n 0)).add (error_limit hf m n))
    (ha.mono fun _ h => h.upper m n)
  lower m n := le_of_tendsto_of_tendsto ((entry_limit hf m 0 0 m).mul (entry_limit hf 0 n n 0))
    ((entry_limit hf m n n m).add (error_limit hg m n)) (ha.mono fun _ h => h.lower m n)

theorem cluster (U : Ultrafilter ι) (ha : ∀ᶠ a in (U : Filter ι), Surface (F a) (G a))
    (hF : ∀ x y, ∃ C : ℝ, ∀ᶠ a in (U : Filter ι), (F a [x] [y]).re ≤ C)
    (hG : ∀ x y, ∃ C : ℝ, ∀ᶠ a in (U : Filter ι), (G a [x] [y]).re ≤ C) :
    ∃ A B : Data Bool, Surface A B ∧
      (∀ p n, Tendsto (fun a => F a p n) U (𝓝 (A p n))) ∧
      (∀ p n, Tendsto (fun a => G a p n) U (𝓝 (B p n))) := by
  obtain ⟨A, hf⟩ := cluster_data U (A := F) (bound_of_pairs (ha.mono fun _ h => h.direct) hF)
  obtain ⟨B, hg⟩ := cluster_data U (A := G) (bound_of_pairs (ha.mono fun _ h => h.reverse) hG)
  exact ⟨A, B, of_tendsto ha hf hg, hf, hg⟩

end Limit

theorem model {F G : Data Bool} {d : ℕ} (hs : Surface F G) (hd : 0 < d)
    (hl : ∀ p n, d < p.count true → F p n = 0)
    (hf : F [false] [false] = 0) (hg : G [false] [false] = 0)
    (h1 : entry F 1 0 0 1 = 1) (h2 : entry F 2 0 0 2 = 2 * (1 - (d : ℝ)⁻¹)) :
    Model d F where
  toResult := hs.direct
  pos := hd
  left := hl
  right p n hn := (hs.mirror p n).trans (hl n p hn)
  missing := hf
  mirror := hs.mirror
  unit := h1
  second := h2
  neutral m n _ _ := by
    have he : entry F 0 n n 0 = entry F n 0 0 n :=
      congrArg Complex.re (hs.mirror (row 0 n) (row n 0))
    rw [← he]
    apply le_antisymm
    · simpa only [error, hf, Complex.zero_re, mul_zero, zero_mul, add_zero] using hs.upper m n
    · simpa only [error, hg, Complex.zero_re, mul_zero, zero_mul, add_zero] using hs.lower m n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface

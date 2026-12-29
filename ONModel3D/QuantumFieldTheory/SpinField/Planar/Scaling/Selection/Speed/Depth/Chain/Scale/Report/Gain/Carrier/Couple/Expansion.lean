module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-! Potential differences along a chain, expanded in the low part which
is removed at every step. The removed coefficients solve a causal
recursion, and the expansion is exact up to constants and local
translation differences. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple

open Finset MeasureTheory NonGaussian Reference
open Meet.Reading (Hilbert)
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The solution of the causal recursion for the removed coefficients. -/
noncomputable def solve (M : ℕ → ℕ → E →ₗ[ℝ] E) (b : ℕ → ℕ → E) (j : ℕ) : E :=
  ∑ i : Fin j, M i j (solve M b i)+∑ i ∈ range (j+1), b i j
termination_by j
decreasing_by exact i.isLt

theorem solve_eq (M : ℕ → ℕ → E →ₗ[ℝ] E) (b : ℕ → ℕ → E) (j : ℕ) :
    solve M b j = ∑ i ∈ range j, M i j (solve M b i)+∑ i ∈ range (j+1), b i j := by
  rw [solve,Fin.sum_univ_eq_sum_range (fun i => M i j (solve M b i)) j]

/-- One step of the expansion. The low part of the old sum is exactly
the new coefficient. -/
theorem advance_sum {X X' : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup X'] [Module ℝ X']
    (P : X →ₗ[ℝ] X') (U : E →ₗ[ℝ] X) (j : ℕ) {M : ℕ → E →ₗ[ℝ] E} {L : ℕ → E →ₗ[ℝ] X}
    {L' : ℕ → E →ₗ[ℝ] X'} {W : ℕ → X} {W' : ℕ → X'} {Z : X'} {a b : ℕ → E}
    (hL₀ : ∀ x, L' j x = P (U x)) (hL : ∀ i < j, ∀ x, L' i x = P (L i x-U (M i x)))
    (hW₀ : W' (j+1) = Z) (hW : ∀ i ≤ j, W' i = P (W i-U (b i)))
    (ha : a j = ∑ i ∈ range j, M i (a i)+∑ i ∈ range (j+1), b i) :
    ∑ i ∈ range (j+1), L' i (a i)+∑ i ∈ range (j+2), W' i =
      P (∑ i ∈ range j, L i (a i)+∑ i ∈ range (j+1), W i)+Z := by
  have h₁ : ∑ i ∈ range j, L' i (a i) =
      P (∑ i ∈ range j, L i (a i))-P (U (∑ i ∈ range j, M i (a i))) := by
    simp only [map_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by rw [hL i (mem_range.mp hi),map_sub]
  have h₂ : ∑ i ∈ range (j+1), W' i =
      P (∑ i ∈ range (j+1), W i)-P (U (∑ i ∈ range (j+1), b i)) := by
    simp only [map_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by
      rw [hW i (Nat.le_of_lt_succ (mem_range.mp hi)),map_sub]
  rw [sum_range_succ,sum_range_succ _ (j+1),h₁,h₂,hL₀,hW₀,map_add]
  rw [ha,map_add,map_add]
  abel

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {r : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {n : ℕ}

/-- Both kernels and all inputs are carried by the posterior after the
low part `U` with the recorded coefficient has been removed. -/
structure Expansion (hh : ∀ i, Homogeneous (q i)) (hq : ∀ i S x, 0 < entries (q i) S x)
    (hs : ∀ i < n, K.push (q i) = q (i+1)) (U : ∀ i, E →ₗ[ℝ] Hilbert (q i))
    (M : ℕ → ℕ → E →ₗ[ℝ] E) (L : ∀ _ j : ℕ, E →ₗ[ℝ] Hilbert (q j))
    (Z : ∀ i, Hilbert (q i)) (b : ℕ → ℕ → E) (W : ∀ _ j : ℕ, Hilbert (q j)) : Prop where
  first : ∀ i (hi : i < n) x, L i (i+1) x = advance (hh i) (hq i) (hs i hi) (U i x)
  next : ∀ i j (hj : j < n), i < j → ∀ x,
    L i (j+1) x = advance (hh j) (hq j) (hs j hj) (L i j x-U j (M i j x))
  start : ∀ i ≤ n, W i i = Z i
  step : ∀ i j (hj : j < n), i ≤ j →
    W i (j+1) = advance (hh j) (hq j) (hs j hj) (W i j-U j (b i j))

/-- The sum of all low contributions and all remaining inputs. -/
@[expose] noncomputable def total (M : ℕ → ℕ → E →ₗ[ℝ] E) (L : ∀ _ j : ℕ, E →ₗ[ℝ] Hilbert (q j))
    (b : ℕ → ℕ → E) (W : ∀ _ j : ℕ, Hilbert (q j)) (j : ℕ) : Hilbert (q j) :=
  ∑ i ∈ range j, L i j (solve M b i)+∑ i ∈ range (j+1), W i j

variable {hh : ∀ i, Homogeneous (q i)} {hq : ∀ i S x, 0 < entries (q i) S x}
    {hs : ∀ i < n, K.push (q i) = q (i+1)} {U : ∀ i, E →ₗ[ℝ] Hilbert (q i)}
    {M : ℕ → ℕ → E →ₗ[ℝ] E} {L : ∀ _ j : ℕ, E →ₗ[ℝ] Hilbert (q j)}
    {Z : ∀ i, Hilbert (q i)} {b : ℕ → ℕ → E} {W : ∀ _ j : ℕ, Hilbert (q j)}

theorem Expansion.total_zero (h : Expansion hh hq hs U M L Z b W) : total M L b W 0 = Z 0 := by
  rw [total,sum_range_zero,zero_add,sum_range_one]
  exact h.start 0 (Nat.zero_le _)

theorem Expansion.total_succ (h : Expansion hh hq hs U M L Z b W) (j : ℕ) (hj : j < n) :
    total M L b W (j+1) = advance (hh j) (hq j) (hs j hj) (total M L b W j)+Z (j+1) :=
  advance_sum (advance (hh j) (hq j) (hs j hj)).toLinearMap (U j) j (M := fun i => M i j)
    (L := fun i => L i j) (L' := fun i => L i (j+1)) (W := fun i => W i j)
    (W' := fun i => W i (j+1)) (a := solve M b) (b := fun i => b i j)
    (h.first j hj) (fun i hi => h.next i j hj hi) (h.start (j+1) hj)
    (fun i hi => h.step i j hj hi) (solve_eq M b j)

theorem Expansion.coupled {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∀ k : ℕ, 1 ≤ k → ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r n : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {ε d D : ℝ}
      {hh : ∀ i, Homogeneous (q i)} {hq : ∀ i S x, 0 < entries (q i) S x}
      {hs : ∀ i < n, K.push (q i) = q (i+1)} {U : ∀ i, E →ₗ[ℝ] Hilbert (q i)}
      {M : ℕ → ℕ → E →ₗ[ℝ] E} {L : ∀ _ j : ℕ, E →ₗ[ℝ] Hilbert (q j)}
      {Z : ∀ i, Hilbert (q i)} {b : ℕ → ℕ → E} {W : ∀ _ j : ℕ, Hilbert (q j)}
      (hc : Meet.Mixing.Interior K), ε ≤ η → 0 < d → 0 ≤ D →
      (∀ i t : ℕ, i+t < n → ∀ m ≥ 4, Tree.Visits ν (q i).toMeasure id
        (Tree.power (Meet.Terminal.rule hc) t) m ε) →
      Expansion hh hq hs U M L Z b W → ∀ V : ∀ i, Hilbert (q i),
      Shifts (hh 0) (2*(2*k)) d D (V 0-Z 0) →
      (∀ i (hi : i < n), Shifts (hh (i+1)) (2*(2*k)) d D
        (V (i+1)-(advance (hh i) (hq i) (hs i hi) (V i)+Z (i+1)))) →
      ∀ j ≤ n, Shifts (hh j) (2*k) (min c (d/2)) (C*(j+1)*(width r:ℝ)^(3*j)*D)
        (V j-total M L b W j) := by
  obtain ⟨η,hη,hsum⟩ := Shifts.accumulate hν
  refine ⟨η,hη,fun k hk => ?_⟩
  obtain ⟨c,hc₀,C,hC,hsum⟩ := hsum k hk
  refine ⟨c,hc₀,C,hC,?_⟩
  intro A _ _ _ _ r n K q ε d D hh hq hs U M L Z b W hc hε hd hD hv h V hV₀ hV j hj
  refine hsum hc hε hd hD j hh hq (fun i hi => hs i (hi.trans_le hj))
    (fun i t hi => hv i t (hi.trans_le hj)) (fun i => V i-total M L b W i) ?_ fun i hi => ?_
  · rw [h.total_zero]
    exact hV₀
  · have he : V (i+1)-total M L b W (i+1)-
        advance (hh i) (hq i) (hs i (hi.trans_le hj)) (V i-total M L b W i) =
        V (i+1)-(advance (hh i) (hq i) (hs i (hi.trans_le hj)) (V i)+Z (i+1)) := by
      rw [h.total_succ i (hi.trans_le hj),map_sub]
      abel
    rw [he]
    exact hV i (hi.trans_le hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple

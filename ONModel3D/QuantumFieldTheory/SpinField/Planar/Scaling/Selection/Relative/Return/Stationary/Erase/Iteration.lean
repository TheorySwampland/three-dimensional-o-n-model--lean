module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Erase

/-! Follow the erased site to the root and use its vanishing ordinary
prediction to erase one additional homogeneous order per step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Filter Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Insertion
open Packet.Field Finset Module MvPowerSeries

private theorem lift_leading_of_zero {ι E : Type} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    (A : (ι →₀ ℕ) → End ℝ E) (x : Series ι E) (d : ι →₀ ℕ)
    (hx : ∀ e, e.degree < d.degree → term e x = 0) :
    term d (lift A x) = A 0 (term d x) := by
  rw [lift_term,sum_eq_single_of_mem (0,d) (by simp)]
  intro a ha hne
  have h₁ : a.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by simpa [h0] using mem_antidiagonal.mp ha))
  have hh := congrArg Finsupp.degree (mem_antidiagonal.mp ha)
  rw [map_add] at hh
  have h₂ := (Finsupp.degree_eq_zero_iff _).not.mpr h₁
  rw [hx a.2 (by omega),map_zero]

private theorem change_preserves_zero {ι E : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] (b : ι → MvPowerSeries ι ℝ)
    (x : Series ι E) (d : ι →₀ ℕ) (hx : ∀ e, e.degree ≤ d.degree → term e x = 0) :
    term d (change b x) = 0 := by
  simp only [change,AddMonoidHom.coe_mk,ZeroHom.coe_mk,term_ofFn]
  refine sum_eq_zero fun e he => ?_
  have hm : e.degree < d.degree+1 := by
    simpa only [Series.cutoff,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using he
  rw [hx e (Nat.le_of_lt_succ hm),smul_zero]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)

local notation "T" => s.dynamics.T s.dynamics.potential
local notation "B" => backward s.dynamics.b T
local notation "G" => fun i : Site =>
  Density.gamma (weight_root v.estimates s.dynamics.potential s.dynamics.initial v.homogeneous i) i

theorem packet_backward_gain (x : Series (Fin r) (regular v.fixed)) (n : ℕ)
    (hx : lift (G 0) x = 0) (hz : ∀ d, d.degree < n → term d x = 0)
    (d : Fin r →₀ ℕ) (hd : d.degree ≤ n) :
    term d (B x) = 0 := by
  change term d (change s.dynamics.b (lift T x)) = 0
  apply change_preserves_zero
  intro e he
  have hlow (d' : Fin r →₀ ℕ) (hd' : d'.degree < e.degree) : term d' x = 0 :=
    hz d' (hd'.trans_le (he.trans hd))
  have hΓ : LocalTest.eliminate v.estimates 0 (term e x) = 0 := by
    have hh := congrArg (term e) hx
    simpa only [lift_leading_of_zero _ _ _ hlow,Density.gamma_zero,map_zero] using hh
  rw [lift_leading_of_zero _ _ _ hlow,
    (s.dynamics.posterior s.dynamics.potential s.dynamics.initial).approaches.start]
  exact central_hole v _ hΓ

theorem packet_backward_erases (i : Site) (x : Series (Fin r) (regular v.fixed))
    (hx : lift (G i) x = 0) (M : ℕ) :
    ∃ k, ∀ d : Fin r →₀ ℕ, d.degree ≤ M → term d (B^[k] x) = 0 := by
  obtain ⟨hC,_⟩ := (Return.Local.posterior_agreement s).posterior v.interior v.dimension
  let R := hC.system (step_zero s.dynamics.graph.zero) s.dynamics.center s.dynamics.right
    (s.dynamics.law.reverse s.dynamics.graph.zero s.dynamics.center s.dynamics.right)
  have hA (k : ℕ) : lift (G ((parent v.K)^[k] i)) (B^[k] x) = 0 :=
    R.ancestor (i := i) (w := x) hx k
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hC.root i)
  have hr (l : ℕ) (hl : k ≤ l) : lift (G 0) (B^[l] x) = 0 := by
    have h := hA l
    rwa [hk l hl] at h
  have hg (n : ℕ) (d : Fin r →₀ ℕ) (hd : d.degree < n) :
      term d (B^[k+n] x) = 0 := by
    induction n generalizing d with
    | zero => omega
    | succ n ih =>
      rw [Nat.add_succ,Function.iterate_succ_apply']
      apply packet_backward_gain s _ n (hr (k+n) (Nat.le_add_right k n))
      · intro e he
        exact ih e he
      exact Nat.le_of_lt_succ hd
  exact ⟨k+(M+1),fun d hd => hg (M+1) d (Nat.lt_succ_of_le hd)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end

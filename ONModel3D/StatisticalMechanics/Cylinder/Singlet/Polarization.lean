module

public import ONModel3D.StatisticalMechanics.Cylinder.Singlet.Metric
import Mathlib.Tactic

/-! The singlet multiplicities at one and two slots, also for a one-dimensional transverse space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet

open Finset MeasureTheory Filter
open scoped Topology Matrix

variable {N L : ℕ+} {β ρ lead : ℝ} {p : Option Momentum} {a : Occupation}

theorem multiplicity_one (N : ℕ+) (a : Occupation) (h : Fintype.card (Slot a) = 1) :
    multiplicity (action N) a = 0 := by
  obtain ⟨t, ht⟩ := Fintype.card_eq_one_iff.mp h
  have hb : Submodule.span ℂ {v : Tensor N (Slot a) | IsPolarization a v ∧ Fixed v} = ⊥ := by
    rw [eq_bot_iff, Submodule.span_le]
    rintro v ⟨hp, hf⟩
    apply (Submodule.mem_bot ℂ).mpr
    funext i
    by_cases hi : i t = 0
    · exact hp.1 i ⟨t, hi⟩
    · exact hf.vanish i t hi fun r hr => (hr (ht r)).elim
  rw [multiplicity_eq, hb, finrank_bot]

theorem scalar_metric {v : Tensor N (Slot a)} (e : Fin 2 ≃ Slot a)
    (hp : IsPolarization a v) (hf : Fixed v) {k : Fin N} (hk : k ≠ 0) :
    v (fun _ => k) • metric N (Slot a) = v := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases h₀ : i (e 0) = 0
  · rw [hp.1 i ⟨e 0, h₀⟩, (metric_polarization N a).1 i ⟨e 0, h₀⟩, mul_zero]
  by_cases hi : i (e 0) = i (e 1)
  · have h : i = fun _ => i (e 0) := (two_const e _ _).mpr ⟨rfl, hi.symm⟩
    rw [h, metric_diag (e 0) h₀, mul_one]
    exact hf.diagonal hk h₀
  have hz : v i = 0 := by
    apply hf.vanish i (e 0) h₀
    intro r hr
    rw [(two_cases e r).resolve_left hr]
    exact Ne.symm hi
  rw [hz, metric_two e, ite_eq_right hi, ite_eq_right h₀, zero_mul, sub_zero, mul_zero]

theorem multiplicity_two (hN : 2 ≤ N.val) (a : Occupation) (h : Fintype.card (Slot a) = 2) :
    multiplicity (action N) a = 1 := by
  let e : Fin 2 ≃ Slot a := (Fintype.equivFinOfCardEq h).symm
  let k : Fin N := ⟨1, hN⟩
  have hk : k ≠ 0 := fun he => Nat.one_ne_zero (congrArg Fin.val he)
  refine multiplicity_of_basis ?_ (metric_polarization N a) (metric_fixed N e)
    (fun v hp hf => ⟨_, scalar_metric e hp hf hk⟩)
  intro hz
  have ht := metric_diag (e 0) hk
  rw [hz] at ht
  exact zero_ne_one ht

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet
end

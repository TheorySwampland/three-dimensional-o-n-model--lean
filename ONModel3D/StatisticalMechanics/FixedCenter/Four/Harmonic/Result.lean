module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Harmonic.Quartic
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism.Uniform

/-! The two endpoint tests of oneaxis/branch.md on periodic
prisms. The field is fixed before the two volume limits. The constant and
the thresholds for each field are simultaneous over all coordinate planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Harmonic

open Filter PhaseDiagram
open Five.Harmonic (Upper second imaginary fourth easy outside eighth)
open Moderate.Coupling (Distinct)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

open Large (side)
open Five.Prism (Quad scalar on_prism)

variable {N : ℕ+} {β q : ℝ} {u v : Fin N}

theorem uniform {k : ℕ} (hβ : 0 ≤ β) (h : ∀ {a b c d : Fin N}, Distinct a b c d →
    Upper β q (endpoint a b c d k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ᶠ j in atTop, ∀ᶠ m in atTop, ∀ a b c d : Fin N, Distinct a b c d →
        scalar β (endpoint a b c d k) t (side m) (side j) ≤
          C * t ^ q * Fintype.card (Five.Prism.Site (side m) (side j)) := by
  classical
  have he (p : Quad N) := on_prism hβ (h p.property)
  choose C _ hC using he
  obtain ⟨A, hA⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 1 A, zero_lt_one.trans_le (le_max_left _ _), fun t ht ht' => ?_⟩
  filter_upwards [Filter.eventually_all.mpr fun p => hC p t ht ht'] with j hj
  filter_upwards [Filter.eventually_all.mpr hj] with m hm a b c d hd
  let p : Quad N := ⟨(a, b, c, d), hd⟩
  have hc := (hA (Set.mem_range_self p)).trans (le_max_right 1 A)
  exact (hm p).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ht.le _)) (Nat.cast_nonneg _))

theorem bound (hN : 8 ≤ N.val) (hβ : 0 < β) (hp : Four.PressureBound β u v) (huv : u ≠ v) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ᶠ j in atTop, ∀ᶠ m in atTop, ∀ a b c d : Fin N, Distinct a b c d →
        scalar β (endpoint a b c d 1) t (side m) (side j) ≤
          C * t ^ Four.r * Fintype.card (Five.Prism.Site (side m) (side j)) ∧
        scalar β (endpoint a b c d 2) t (side m) (side j) ≤
          C * t ^ Four.harmonic * Fintype.card (Five.Prism.Site (side m) (side j)) := by
  have hn : 4 ≤ N.val := by omega
  obtain ⟨A, hA, ha⟩ := uniform hβ.le (fun hd => first hn hp huv hd)
  obtain ⟨B, hB, hb⟩ := uniform hβ.le (fun hd => second_endpoint hn hβ hp huv hd)
  refine ⟨A + B, add_pos hA hB, fun t ht ht' => ?_⟩
  filter_upwards [ha t ht ht', hb t ht ht'] with j h₁ h₂
  filter_upwards [h₁, h₂] with m hm hm' a b c d hd
  exact ⟨(hm a b c d hd).trans (by gcongr; linarith),
    (hm' a b c d hd).trans (by gcongr; linarith)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Harmonic
end

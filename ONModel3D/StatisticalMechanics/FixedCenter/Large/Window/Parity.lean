module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Color
public import Mathlib.Data.ZMod.Basic

/-! A quotient by a lattice of even vectors is bipartite, as used for the
resampling in uniform-phase-diagram/center/smooth.md, lines 53–55. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open Filter

/-- The parity of the sum of the coordinates. -/
def parity : Site →+ ZMod 2 where
  toFun x := ∑ l, (x l : ZMod 2)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

theorem parity_single (l : Fin 3) : parity (Pi.single l 1) = 1 := by
  change ∑ m, ((Pi.single l (1:ℤ) : Site) m : ZMod 2) = 1
  rw [Finset.sum_eq_single l]
  · simp
  · intro m _ hm
    simp [Pi.single_eq_of_ne hm]
  · simp

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

theorem exists_bipartite {p : Site →+ T} (hs : Function.Surjective p)
    (h : ∀ x, p x = 0 → ∀ l, (2 : ℤ) ∣ x l) : ∃ C : Finset T, Bipartite p C := by
  classical
  have hp (x : Site) (hx : p x = 0) : parity x = 0 := by
    change ∑ l, (x l : ZMod 2) = 0
    exact Finset.sum_eq_zero fun l _ => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (h x hx l)
  have h2 (z : ZMod 2) : z = 0 ∨ z = 1 := by
    fin_cases z
    exacts [Or.inl rfl, Or.inr rfl]
  let C : Finset T := Finset.univ.filter fun t => ∃ x, p x = t ∧ parity x = 0
  have hC (x : Site) : p x ∈ C ↔ parity x = 0 := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨y, hy, h0⟩ => ?_, fun h0 => ⟨x, rfl, h0⟩⟩
    have he := hp (x - y) (by rw [map_sub, hy, sub_self])
    rwa [map_sub, h0, sub_zero] at he
  refine ⟨C, fun t ht l hl => ?_, fun t ht l hl => ?_⟩
  · obtain ⟨x, rfl⟩ := hs t
    rw [← map_add, hC, map_add, parity_single, (hC x).mp ht, zero_add] at hl
    exact one_ne_zero hl
  · obtain ⟨x, rfl⟩ := hs t
    rw [Finset.mem_compl, hC] at ht
    rw [← map_add, Finset.mem_compl, hC, map_add, parity_single] at hl
    rcases h2 (parity x) with h0 | h1
    · exact ht h0
    · exact hl (by rw [h1]; decide)

theorem eventually_bipartite (c : Covering) :
    ∀ᶠ n in atTop, ∀ _ : DecidableEq (c.Cell n), ∃ C : Finset (c.Cell n), Bipartite (c.map n) C := by
  filter_upwards [c.fine 2 two_pos] with n hn _
  exact exists_bipartite (c.surjective n) hn

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end

module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Chart
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Gradient

/-! Prescribe a separate angle on each thickened layer, with a common
exterior value, os/vector/bridge.md, lines 40–44 and 54–59. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open PhaseDiagram LayerChain

variable {T K : Type} [AddCommGroup T] [DecidableEq T] [Fintype T] [Fintype K]
    {p : Site →+ T} {k : Fin 3} {L w : ℕ} {t : K → ℤ} {β : ℝ}

theorem Chart.interpolate (H : Chart p k L w t) (hK : Fintype.card K ≤ 3) (hβ : 0 ≤ β)
    {J : T × Fin 3 → ℝ} (hJ : ∀ e, J e ≤ β) {s : ℕ} (hs : s ≤ 3*w)
    (c : ℝ) (a : K → ℝ) (ha : ∀ b, |a b| ≤ Real.pi) :
    ∃ f : T → ℝ, (∀ b, ∀ x ∈ region p k L (t b) s, f x = c + a b) ∧
      (∀ x ∉ layers p k L t (s+w), f x = c) ∧
      (∑ e : T × Fin 3, J e * (f e.1 - f (torusTarget p e))^2) / 2 ≤
        (1296 * β * Real.pi^2 / w) * ((face k L).card : ℝ) := by
  have hw := H.pos
  have hL : s+w ≤ L := le_trans (by omega) H.wide
  choose g hg hz he using fun b => exists_ramp k (t b) hw hs hL (H.injective b (by omega))
  refine ⟨fun x => c + ∑ b, a b * g b x, ?_, ?_,
    sum_energy_three k L w Prod.fst (torusTarget p) hβ hJ g a c hK he ha⟩
  · intro b x hx
    dsimp only
    rw [Fintype.sum_eq_single b, hg b x hx, mul_one]
    intro d hd
    have hn : x ∉ region p k L (t d) (s+w) :=
      fun h => hd (H.unique (by omega) (by omega) h hx)
    rw [hz d x hn, mul_zero]
  · intro x hx
    have hn (b : K) : x ∉ region p k L (t b) (s+w) :=
      fun h => hx (mem_layers.mpr ⟨b,h⟩)
    simp only [fun b => hz b x (hn b), mul_zero, Finset.sum_const_zero, add_zero]

theorem Chart.inner_trial (H : Chart p k L w t) (hK : Fintype.card K ≤ 3) (hβ : 0 ≤ β)
    {J : T × Fin 3 → ℝ} (hJ : ∀ e, J e ≤ β) :
    ∃ f : T → ℝ, (∀ x ∈ layers p k L t 0, f x = 0) ∧
      (∀ x ∈ interface p k L t w, f x = Real.pi / 2) ∧
      (∑ e : T × Fin 3, J e * (f e.1 - f (torusTarget p e))^2) / 2 ≤
        (1296 * β * Real.pi^2 / w) * ((face k L).card : ℝ) := by
  have ha : |-(Real.pi / 2)| ≤ Real.pi := by
    rw [abs_neg, abs_of_pos (half_pos Real.pi_pos)]
    exact half_le_self_iff.mpr Real.pi_pos.le
  obtain ⟨f, hi, ho, he⟩ := H.interpolate hK hβ hJ (Nat.zero_le _) (Real.pi / 2)
    (fun _ => -(Real.pi / 2)) (fun _ => ha)
  rw [zero_add] at ho
  refine ⟨f, ?_, fun x hx => ho x (Finset.mem_sdiff.mp hx).2, he⟩
  intro x hx
  obtain ⟨b, hb⟩ := mem_layers.mp hx
  exact (hi b x hb).trans (add_neg_cancel _)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end

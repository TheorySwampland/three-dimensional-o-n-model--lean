module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Interpolation
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Index the disjoint interfaces and interpolate their prescribed
angles to zero outside the layers, os/vector/bridge.md, lines 54–59. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open PhaseDiagram LayerChain

variable {T K : Type} [AddCommGroup T] [DecidableEq T] [Fintype K]
    {p : Site →+ T} {k : Fin 3} {L w : ℕ} {t : K → ℤ} {β : ℝ}

theorem Chart.exists_index (H : Chart p k L w t) [Nonempty K] :
    ∃ r : T → K, ∀ b, ∀ x ∈ interface p k L t w ∩ region p k L (t b) (w+1), r x = b := by
  have hw := H.pos
  have he (x : T) : ∃ b : K, ∀ d, x ∈ region p k L (t d) (w+1) → b = d := by
    by_cases hx : x ∈ layers p k L t (w+1)
    · obtain ⟨b, hb⟩ := mem_layers.mp hx
      exact ⟨b, fun _ hd => H.unique (by omega) (by omega) hb hd⟩
    · exact ⟨Classical.choice ‹Nonempty K›, fun d hd => (hx (mem_layers.mpr ⟨d,hd⟩)).elim⟩
  choose r hr using he
  exact ⟨r, fun b x hx => hr x b (Finset.mem_inter.mp hx).2⟩

theorem Chart.outer_trial [Fintype T] (H : Chart p k L w t) (hK : Fintype.card K ≤ 3)
    (hβ : 0 ≤ β) {J : T × Fin 3 → ℝ} (hJ : ∀ e, J e ≤ β)
    (r : T → K) (hr : ∀ b, ∀ x ∈ interface p k L t w ∩ region p k L (t b) (w+1), r x = b)
    (a : K → Circle) :
    ∃ f : T → ℝ, (∀ x ∈ interface p k L t w, Circle.exp (f x) = a (r x)) ∧
      (∑ e : T × Fin 3, J e * (f e.1 - f (torusTarget p e))^2) / 2 ≤
        (1296 * β * Real.pi^2 / w) * ((face k L).card : ℝ) := by
  have hw := H.pos
  obtain ⟨f, hi, _, he⟩ := H.interpolate hK hβ hJ (by omega : w+1 ≤ 3*w)
    0 (fun b => Complex.arg (a b)) (fun _ => Complex.abs_arg_le_pi _)
  refine ⟨f, ?_, he⟩
  intro x hx
  obtain ⟨b,hb⟩ := mem_layers.mp (Finset.mem_sdiff.mp hx).1
  rw [hr b x (Finset.mem_inter.mpr ⟨hx,hb⟩), hi b x hb, zero_add, Circle.exp_arg]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end

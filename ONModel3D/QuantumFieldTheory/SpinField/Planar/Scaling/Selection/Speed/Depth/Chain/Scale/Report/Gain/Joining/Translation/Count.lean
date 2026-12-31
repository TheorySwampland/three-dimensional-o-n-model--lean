module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Choices
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! There are uniformly finitely many possible first active subsets at a fixed order and a fixed number of marked positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach

open Finset Filter Shield.Frontier.Letter
open Real (exp log)
open Joining.Precision.Partition (next count_next added_next free free_disjoint)
open scoped Classical Topology

theorem charge_radius (D : ℕ) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ exp (2*x*D) ≤ 2 := by
  have ht : Tendsto (fun x : ℝ => exp (2*x*D)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).const_mul 2).mul_const (D:ℝ)).rexp)
  have h₁ : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  exact (h₁.and (((eventually_le_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono
    nhdsWithin_le_nhds).and (ht.eventually_le_const one_lt_two))).exists

theorem hits_card {X : Type} {D : ℕ} {G : Mesh X} (hg : G.Capacity D) (S P : Finset X) :
    (G.hits S (fun i => {i}) P).card ≤ D * P.card := by
  refine (card_le_card ?_).trans (G.area hg P)
  intro i hi
  obtain ⟨_,z,hz,hi⟩ := mem_filter.mp hi
  exact (mem_singleton.mp hi) ▸ hz

theorem initial_count (D p k : ℕ) : ∃ H : ℕ, ∀ (G : Mesh Site) (R : Register Site)
    (S : Finset Site), G.Capacity D → (R.current 0).card ≤ p → ∀ r ≤ k,
      ((starts G R S).filter (fun V => V.card ≤ r)).card ≤ H := by
  obtain ⟨x,hx,hx',he⟩ := charge_radius D
  refine ⟨⌈exp (2*x*D*p)/x^k⌉₊,?_⟩
  intro G R S hg hp r hr
  let U := fun i : Site => ({i}:Finset Site)
  have hh := hits_card hg S
  have hd (i : Site) (_ : i ∈ S) : (G.neighbors S U i).card ≤ D := by
    have he := hh {i}
    rw [card_singleton,mul_one] at he
    exact he
  have hs : (G.hits S U (R.current 0)).card ≤ D*p :=
    (hh _).trans (Nat.mul_le_mul_left D hp)
  have hb := site_budget hx.le he hd hs
  refine Nat.cast_le (α := ℝ) |>.mp ((le_trans ?_ (Nat.le_ceil _)))
  rw [le_div_iff₀ (by positivity),← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ hb
  apply le_trans (sum_le_sum fun V hv => pow_le_pow_of_le_one hx.le hx'
    ((mem_filter.mp hv).2.trans hr))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach
end

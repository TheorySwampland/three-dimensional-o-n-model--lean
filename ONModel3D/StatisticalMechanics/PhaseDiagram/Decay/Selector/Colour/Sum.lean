module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour.Passage

/-! Summation over the spin components projects the open path onto charge one.
The remaining labels contribute the mean of their closed cycles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour

open Finset MeasureTheory Filter
open Fat
open Mass (Space tours)
open Mark (Masses Converges)
open scoped ComplexConjugate
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {V : Type} [Fintype V] {D g n : ℕ} {α t : ℝ}
  {h : Threshold.BoundaryState β ν} {M : Masses} {A : Filter (ℕ × ℕ)}
  {z : V → Cell} {c : V → ZMod 3}

theorem rest_list [NeBot A] (E : Frame N) (hij : i ≠ j) (hA : A ≤ State.lattice)
    (hm : Converges h i j D A M) (hD : ∀ v, z v ∈ cube D g) (hc : ∀ v, c v ≠ 0)
    (l : List V) :
    rest M g z c (univ \ l.toFinset) =
      mean (M g {v // v ∉ l}) (fun v => z v) (fun v => c v) := by
  rw [← Complex.ofReal_inj]
  refine tendsto_nhds_unique (tendsto_rest E hij hA hm hD hc _) ?_
  refine (tendsto_doubles E hij hA hm (z := fun v : {v // v ∉ l} => z v) (c := fun v => c v)
    (fun v => hD v) (fun v => hc v)).congr fun a => ?_
  refine integral_congr_ae (.of_forall fun s => ?_)
  rw [doubles, doubles, prod_subtype (univ \ l.toFinset) (p := fun v => v ∉ l) (by simp)]

theorem select_route (M : Masses) (g : ℕ) (z : V → Cell) (c : V → ZMod 3)
    (α t : ℝ) (f f' : Space → ℝ) {S : Finset V} {l : List V} (hl : l ∈ tours S.card S) :
    (∑ a, (t : ℂ) * (chi (-1) a * route α M g z c univ a f f' l)) =
      if ∑ v ∈ S, c v = 1 then
        ((3 * α ^ S.card * (t * Hit.pair f' (walk g f (l.map z))) *
          rest M g z c (univ \ l.toFinset) : ℝ) : ℂ) else 0 := by
  have h1 : (∑ a, chi (-1) a * chi (∑ v ∈ S, c v) a) =
      if ∑ v ∈ S, c v = 1 then 3 else 0 := by
    rw [← chi_pair]
    exact sum_congr rfl fun a _ => by rw [chi_neg, mul_comm]
  rw [← mul_sum]
  simp only [route, tour_set hl, (Mass.mem_tours rfl hl).1, ← mul_assoc, ← sum_mul, h1]
  split_ifs <;> push_cast <;> ring

/-- The two potentials on the marked cells and the two windows representing them. -/
structure Matches (D g : ℕ) (z : V → Cell) (f f' F F' : Space → ℝ) : Prop where
  window : Window D f
  window' : Window D f'
  free : Free g z univ f f'
  cont : Continuous F
  cont' : Continuous F'
  nonneg : ∀ p, 0 ≤ F p
  nonneg' : ∀ p, 0 ≤ F' p
  fits : ∀ v, Fits g (z v) f F
  fits' : ∀ v, Fits g (z v) f' F'

variable {f f' F F' : Fin n → Space → ℝ}

theorem walk_total {S : Finset V} {l : List V} (hl : l ∈ tours S.card S)
    (h1 : ∑ v ∈ S, c v = 1) (ht : 0 ≤ t)
    (hD : ∀ v, z v ∈ cube D g) (hf : ∀ k, Matches D g z (f k) (f' k) (F k) (F' k)) :
    (∑ k, passage g (fun p => ENNReal.ofReal (t * F k p))
      (fun p => ENNReal.ofReal (F' k p)) (l.map z)).toReal =
      ∑ k, t * Hit.pair (f' k) (walk g (f k) (l.map z)) := by
  have hn : l.map z ≠ [] := by
    intro h
    have h0 : S = ∅ := by rw [← tour_set hl, List.map_eq_nil_iff.mp h, List.toFinset_nil]
    rw [h0, sum_empty] at h1
    exact zero_ne_one h1
  have hx : ∀ x ∈ l.map z, x ∈ cube D g := by
    rintro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact hD v
  have hs (k) := scaled_walk hn hx (hf k).window (hf k).window' (hf k).cont (hf k).cont'
    (hf k).nonneg (hf k).nonneg' (fun x hx => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      exact (hf k).fits v) (fun x hx => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      exact (hf k).fits' v) ht
  rw [ENNReal.toReal_sum fun k _ => (hs k).1]
  exact sum_congr rfl fun k _ => (hs k).2

theorem route_total [NeBot A] (E : Frame N) (hij : i ≠ j) (hA : A ≤ State.lattice)
    (hm : Converges h i j D A M) (α : ℝ) (ht : 0 ≤ t)
    (hD : ∀ v, z v ∈ cube D g) (hc : ∀ v, c v ≠ 0)
    (hf : ∀ k, Matches D g z (f k) (f' k) (F k) (F' k)) (q : ℝ) :
    (∑ k, ∑ a, (t : ℂ) * (chi (-1) a *
      ∑ l ∈ routes univ, route α M g z c univ a (f k) (f' k) l)) =
    (meet α M g ⟨n, fun k x => t * F k x, F', q⟩ ⟨V, z, c⟩ : ℂ) := by
  simp only [mul_sum]
  conv_lhs =>
    arg 2
    ext k
    rw [sum_comm]
  rw [sum_comm, sum_routes, powerset_univ, meet, Complex.ofReal_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun l hl => ?_
  simp only [select_route M g z c α t _ _ hl, rest_list E hij hA hm hD hc l]
  by_cases h1 : ∑ v ∈ S, c v = 1
  · simp only [ite_eq_left h1, walk_total hl h1 ht hD hf, ← Complex.ofReal_sum, ← sum_mul, ← mul_sum]
  · simp only [ite_eq_right h1, Complex.ofReal_zero, sum_const_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Tilt

/-! A bounded family of local words. The same bounds control the root multiplicity and how often an edge can affect the angular field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}

theorem Lift.mono (h : Lift G X Y i k q m) {n : ℕ} (hm : m ≤ n) : Lift G X Y i k q n := by
  obtain ⟨l, hl, ha, he⟩ := h.path
  exact ⟨h.cover, h.origin, l, hl.trans hm, ha, he⟩

theorem Lift.square (h : Lift G X Y i k q m) : Lift G X Y i (2 * k) (q ^ 2) (2 * m) := by
  obtain ⟨l, hl, ha, he⟩ := h.path
  refine ⟨h.cover, h.origin, l ++ l, by rw [List.length_append]; omega, ?_, ?_⟩
  · intro a hmem
    exact ha a (by simpa only [List.mem_append, or_self] using hmem)
  · rw [route_append, ← sq, ← mul_pow, he, anchor, anchor, ← pow_mul, Nat.mul_comm k 2]

variable [Fintype J] [DecidableEq V] [DecidableEq E]

structure Patch (G : Graph N V E) (ξ : J → XY.Charge (Table V E)) (k m : ℕ) where
  root : J → V
  sites : J → Finset V
  edges : J → Finset E
  lift : ∀ j, Lift G (sites j) (edges j) (root j) k (ξ j) m
  sites_card : ∀ j, (sites j).card ≤ m
  edges_card : ∀ j, (edges j).card ≤ m
  root_card : ∀ i, (Finset.univ.filter (fun j => root j = i)).card ≤ m
  touch_card : ∀ e, (Finset.univ.filter (fun j => e ∈ edges j)).card ≤ m

def Family (G : Graph N V E) (ξ : J → XY.Charge (Table V E)) (k m : ℕ) : Prop :=
  Nonempty (Patch G ξ k m)

theorem Family.mono (h : Family G ξ k m) {n : ℕ} (hm : m ≤ n) : Family G ξ k n := by
  obtain ⟨P⟩ := h
  exact ⟨P.root, P.sites, P.edges, fun j => (P.lift j).mono hm,
    fun j => (P.sites_card j).trans hm, fun j => (P.edges_card j).trans hm,
    fun i => (P.root_card i).trans hm, fun e => (P.touch_card e).trans hm⟩

theorem Family.square (h : Family G ξ k m) :
    Family G (fun j => ξ j ^ 2) (2 * k) (2 * m) := by
  obtain ⟨P⟩ := h
  have hm : m ≤ 2 * m := by omega
  exact ⟨P.root, P.sites, P.edges, fun j => (P.lift j).square,
    fun j => (P.sites_card j).trans hm, fun j => (P.edges_card j).trans hm,
    fun i => (P.root_card i).trans hm, fun e => (P.touch_card e).trans hm⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end

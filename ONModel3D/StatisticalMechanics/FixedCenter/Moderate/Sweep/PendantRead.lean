module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Visit
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Model
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.PendantStep

/-! The visits of the pendants of one torus and their read sets, moderate.md, section 四.
A pendant is not read before its visit, and the read set depends only on the coins of the
earlier visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

section Read

variable {N : ℕ+} {T : Type} [Fintype T] [DecidableEq T] {a b : Fin N} (hab : a ≠ b)
  (H : (Vertex T → Spin N) → ℝ) (e : Fin (Fintype.card T) ≃ T) (l : ℝ)

theorem visited_congr {ω ω' : T → Bool} (n : ℕ)
    (hw : ∀ j : Fin (Fintype.card T), j.val < n → ω (e j) = ω' (e j)) (σ : Vertex T → Spin N) :
    visited hab H e l ω σ n = visited hab H e l ω' σ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Record.visited_succ, Record.visited_succ, ih fun j hj => hw j (hj.trans n.lt_succ_self)]
    simp only [Record.step]
    split_ifs with hn <;> simp_all

theorem notMem_visited (ω : T → Bool) (σ : Vertex T → Spin N) (i : Fin (Fintype.card T)) (n : ℕ)
    (hn : n ≤ i.val) : .inr (e i) ∉ visited hab H e l ω σ n := by
  induction n with
  | zero => exact Finset.notMem_empty _
  | succ n ih =>
    rw [Record.visited_succ, Record.step]
    have h1 := ih (n.le_succ.trans hn)
    split_ifs with h2 h3
    · rw [Finset.mem_insert, not_or]
      refine ⟨fun h => ?_, h1⟩
      have h4 := congrArg Fin.val (e.injective (Sum.inr_injective h))
      simp only at h4
      omega
    · exact h1
    · exact h1

/-- The read set of the section over the table of a configuration. -/
theorem visited_lift (ω : T → Bool) (σ : Vertex T → Spin N) (n : ℕ) :
    visited hab H e l ω (lift hab (outer a b σ)) n = visited hab H e l ω σ n :=
  Record.adapted_visited hab e l ω n σ _ fun i _ => (spinProj_lift_outer hab σ i).symm

theorem visited_table (ω : T → Bool) (n : ℕ) (z z' : Table (Vertex T) (Residual a b))
    (h : ∀ i ∈ visited hab H e l ω (lift hab z) n, ∀ k, z (i, k) = z' (i, k)) :
    visited hab H e l ω (lift hab z') n = visited hab H e l ω (lift hab z) n :=
  Record.adapted_visited hab e l ω n _ _ fun i hi => congrArg _ (lift_congr hab (h i hi))

end Read

section Visit

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b : Fin N}

/-- The visits of the pendants in the order `e`. The first axis is `Y`. -/
def pendants (β : ℝ) (p : Site →+ T) (s h : ℝ) (hab : a ≠ b) (e : Fin (Fintype.card T) ≃ T)
    {m : ℕ} (axes : Fin (m + 1) → Residual a b) (q l : ℝ) :
    Visit (Vertex T) (Residual a b) (Fintype.card T) m where
  site i := .inr (e i)
  rest i := .inl (e i)
  axes := axes
  read i ω z := visited hab (pendantAction β p a b s h) e l (ω ∘ e.symm) (lift hab z) i
  x i ω z := first β p s h (e i) hab
    (visited hab (pendantAction β p a b s h) e l (ω ∘ e.symm) (lift hab z) i) (lift hab z)
  d i ω z := second (axes 0).val β p s h (e i) hab
    (visited hab (pendantAction β p a b s h) e l (ω ∘ e.symm) (lift hab z) i) (lift hab z)
  h := h
  p := q
  l := l

/-- The strength of the easy plane at every site. -/
def ease (s : ℝ) : Vertex T → ℝ := Sum.elim (fun _ => 0) fun _ => s

/-- The data of the pendant graph. -/
def pendantData (β : ℝ) (p : Site →+ T) (s h : ℝ) (hab : a ≠ b) :
    Data (Vertex T) (Residual a b) :=
  model hab source (sink p) (strength β) (load h) (ease s)

omit [DecidableEq T] in
/-- The easy plane is a potential of the outer coordinates, up to a constant. -/
theorem pendant_easing (hab : a ≠ b) (β : ℝ) (p : Site →+ T) (s h : ℝ) (σ : Vertex T → Spin N) :
    pendantAction β p a b s h σ = Large.Plane.energy a source (sink p) (strength β) (load h)
      (easing a b (ease s)) σ + s * Fintype.card T := by
  have h1 (t : Spin N) : planar a b t = 1 - ∑ k : Residual a b, t.val k.val ^ 2 := by
    have h2 := Site.sum_sq t
    rw [sum_residual hab] at h2
    rw [planar, eq_sub_iff_add_eq, add_comm]
    exact h2
  rw [Site.pendant_energy, Large.Plane.energy, Large.Plane.energy, easing, Fintype.sum_sum_type]
  simp only [ease, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add, h1,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum]
  ring

omit [AddCommGroup T] [DecidableEq T] in
theorem mean_shift {H K : (Vertex T → Spin N) → ℝ} {r : ℝ} (hr : ∀ σ, H σ = K σ + r)
    (F : (Vertex T → Spin N) → ℝ) : mean H F = mean K F := by
  simp only [mean, partition, hr, Real.exp_add, ← mul_assoc, integral_mul_const]
  exact mul_div_mul_right _ _ (Real.exp_pos r).ne'

/-- Integrals over the table are means of the pendant action. -/
theorem integral_pendantData (hab : a ≠ b) (β : ℝ) (p : Site →+ T) (s h : ℝ)
    {f : Table (Vertex T) (Residual a b) → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂(pendantData β p s h hab).law =
      mean (pendantAction β p a b s h) fun σ => f (outer a b σ) :=
  (integral_model hab hf).trans (mean_shift (pendant_easing hab β p s h) _).symm

end Visit

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end

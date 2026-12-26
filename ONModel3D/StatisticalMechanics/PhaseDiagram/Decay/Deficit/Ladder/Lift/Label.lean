module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slot
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Readout
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Spread

/-! The finer tables in positive/insert.md (5): each slot carries an independent endpoint.
The label of the finer table is the table of sites and its earliest endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint
open Walk (Entry)

variable {V : Type} [Fintype V] [DecidableEq V] {K J m r n : ℕ}

/-- One slot and its own endpoint. -/
abbrev Slot (V : Type) (K : ℕ) := V × Fin (K+1)

/-- A family of orders with independent endpoints. -/
abbrev Pool (V : Type) (K : ℕ) {n : ℕ} (r : Fin n → ℕ) := Σ i : Fin n, Fin (r i) → Slot V K

/-- Project the slots to their sites. -/
def sites (z : Fin r → Slot V K) : Fin r → V := Prod.fst ∘ z

/-- The earliest endpoint of a table of slots. -/
def stop (z : Fin r → Slot V K) : ℕ := first (Prod.snd ∘ z)

/-- Both the sites and the earliest endpoint. -/
def label (z : Fin r → Slot V K) : Entry V × ℕ := (⟨r,sites z⟩, stop z)

/-- The label of a cell in the original space. -/
def cell (x : Cell J K V) : Entry V × ℕ := (Report.table x, Report.final x)

/-- The square root of the product of the endpoint masses. -/
def fraction (site : Fin K → V) (m : ℕ) (z : Fin r → Slot V K) : ℝ :=
  ∏ a, √(own site m (z a).1 (z a).2)

/-- The square root of the endpoint mass of one cell. -/
def base (site : Fin K → V) (m : ℕ) (x : Cell J K V) : ℝ :=
  √(mass site m x.2.1 x.2.2)

omit [Fintype V] [DecidableEq V] in
theorem cell_injective : Function.Injective (cell (J := J) (K := K) (V := V)) := by
  rintro ⟨i,x,e⟩ ⟨j,y,d⟩ h
  have h1 : i = j := Fin.ext (congrArg (fun c => c.1.1) h)
  subst j
  have h2 : e = d := Fin.ext (congrArg Prod.snd h)
  subst d
  have h3 : x = y := by
    simpa [cell, Report.table] using congrArg Prod.fst h
  rw [h3]

omit [Fintype V] in
theorem fraction_sq (site : Fin K → V) (m : ℕ) (z : Fin r → Slot V K) :
    fraction site m z ^ 2 = ∏ a, own site m (z a).1 (z a).2 := by
  rw [fraction, ← prod_pow]
  exact prod_congr rfl fun i _ => Real.sq_sqrt (own_nonneg _ _)

/-- We can sum a function of the label over a fixed order without the independent endpoints. -/
theorem sum_labels (site : Fin K → V) (m r : ℕ) (F : Entry V × ℕ → ℝ) :
    ∑ z : Fin r → Slot V K, fraction site m z ^ 2 * F (label z) =
      ∑ x : Fin r → V, ∑ e : Fin (K+1), mass site m x e * F (⟨r,x⟩,e.val) := by
  let E : (Fin r → Slot V K) ≃ (Fin r → V) × (Fin r → Fin (K+1)) :=
    Equiv.arrowProdEquivProdArrow (Fin r) (fun _ => V) (fun _ => Fin (K+1))
  rw [← Equiv.sum_comp E.symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => Eq.trans ?_ (min_mass (site := site) (m := m) x fun j => F (⟨r,x⟩,j))
  exact sum_congr rfl fun e _ => by rw [fraction_sq]; rfl

/-- Restricting to a single label gives exactly one fiber of the squared weights. -/
theorem fiber_order (site : Fin K → V) (m : ℕ) (a : Cell J K V) (r : ℕ) :
    ∑ z : Fin r → Slot V K, (if label z = cell a then fraction site m z ^ 2 else 0) =
      if r = a.1.val then base site m a ^ 2 else 0 := by
  obtain ⟨i,x,e⟩ := a
  by_cases h : r = i.val
  · subst r
    let F : Entry V × ℕ → ℝ := fun p => if p = (⟨i.val,x⟩,e.val) then 1 else 0
    have h1 := sum_labels site m i.val F
    have h2 (y : Fin i.val → V) (j : Fin (K+1)) : F (⟨i.val,y⟩,j.val) =
        if y = x then if j = e then 1 else 0 else 0 := by
      simp [F, Fin.ext_iff, ite_and]
    simp only [h2, mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq',
      mem_univ, ite_true] at h1
    simp only [F, mul_ite, mul_one, mul_zero] at h1
    rw [ite_eq_left (show i.val = i.val from rfl), base, Real.sq_sqrt (mass_nonneg _ _)]
    exact h1
  · rw [ite_eq_right h]
    exact sum_eq_zero fun z _ => ite_eq_right fun he => h (congrArg (fun p => p.1.1) he)

/-- The labels are neither copied nor merged across different orders. -/
theorem fiber_pool (site : Fin K → V) (m : ℕ) {r : Fin n → ℕ} (hr : Function.Injective r)
    (a : Cell J K V) :
    ∑ z : Pool V K r with label z.2 = cell a, fraction site m z.2 ^ 2 =
      if ∃ i, r i = a.1.val then base site m a ^ 2 else 0 := by
  rw [sum_filter, Fintype.sum_sigma]
  simp only [fiber_order]
  split_ifs with h
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left hi]
    exact fun j _ hj => ite_eq_right fun h1 => hj (hr (h1.trans hi.symm))
  · exact sum_eq_zero fun i _ => ite_eq_right fun hi => h ⟨i,hi⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end

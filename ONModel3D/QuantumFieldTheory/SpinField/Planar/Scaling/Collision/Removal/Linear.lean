module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Contraction

/-! Extension of a labeled spin inequality to nonnegative finite
combinations in each magnetic slot, with both signs kept in one word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal

open MeasureTheory StatisticalMechanics.PhaseDiagram

abbrev Test := C(SpinConfiguration 2, ℂ)

def spin (x : Site) : Test :=
  ⟨fun σ => (XY.point (σ x) : ℂ), continuous_subtypeVal.comp
    (XY.point.continuous.comp (continuous_apply x))⟩

inductive Positive : Test → Prop where
  | atom (x : Site) : Positive (spin x)
  | mix {u v : Test} {a b : ℝ} (hu : Positive u) (hv : Positive v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : Positive (a • u + b • v)

theorem positive_sum (s : Finset Site) (w : Site → ℝ) (hw : ∀ x, 0 ≤ w x) :
    Positive (∑ x ∈ s, w x • spin x) := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : (0 : ℝ) • spin 0 = (0 : Test) := by ext σ; simp
    simpa [hz] using Positive.mix (.atom 0) (.atom 0) (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    simpa only [one_smul] using Positive.mix (.atom x) ih (hw x) zero_le_one

def All (l : List Test) := ∀ u ∈ l, Positive u

theorem extend (P : List Test → Prop) (base : ∀ l : List Site, P (l.map spin))
    (mix : ∀ (s t : List Test) (u v : Test) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      P (s ++ u :: t) → P (s ++ v :: t) → P (s ++ (a • u + b • v) :: t))
    {l : List Test} (hl : All l) : P l := by
  induction l generalizing P with
  | nil => exact base []
  | cons u l ih =>
    have ht : All l := fun v hv => hl v (List.mem_cons_of_mem _ hv)
    have hu := hl u List.mem_cons_self
    clear hl
    induction hu with
    | atom x =>
      exact ih (P := fun m => P (spin x :: m)) (fun m => base (x :: m))
        (fun s t y z => mix (spin x :: s) t y z) ht
    | mix _ _ ha hb hu hv => exact mix [] l _ _ _ _ ha hb hu hv

def value (ν : State) (p n : List Test) : ℂ :=
  ∫ σ, (p.map fun u => u σ).prod * starRingEnd ℂ (n.map fun u => u σ).prod ∂ν.toMeasure

theorem value_spin (ν : State) (p n : List Site) :
    value ν (p.map spin) (n.map spin) = siteMoment ν p n := by
  simp only [value, List.map_map]
  rfl

private theorem continuous_prod (l : List Test) :
    Continuous (fun σ => (l.map fun u => u σ).prod) := by
  induction l with
  | nil => exact continuous_const
  | cons u l ih => exact u.continuous.mul ih

private theorem integrable (ν : State) (p n : List Test) :
    Integrable (fun σ => (p.map fun u => u σ).prod * starRingEnd ℂ (n.map fun u => u σ).prod)
      ν.toMeasure :=
  ((continuous_prod p).mul (Complex.continuous_conj.comp (continuous_prod n))).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem value_left (ν : State) (s t n : List Test) (u v : Test) (a b : ℝ) :
    value ν (s ++ (a • u + b • v) :: t) n =
      (a : ℂ) * value ν (s ++ u :: t) n + (b : ℂ) * value ν (s ++ v :: t) n := by
  rw [value, value, value, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable ν (s ++ u :: t) n).const_mul _)
      ((integrable ν (s ++ v :: t) n).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, Complex.real_smul]
  ring

theorem value_right (ν : State) (p s t : List Test) (u v : Test) (a b : ℝ) :
    value ν p (s ++ (a • u + b • v) :: t) =
      (a : ℂ) * value ν p (s ++ u :: t) + (b : ℂ) * value ν p (s ++ v :: t) := by
  rw [value, value, value, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable ν p (s ++ u :: t)).const_mul _)
      ((integrable ν p (s ++ v :: t)).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, Complex.real_smul,
    map_mul, map_add, Complex.conj_ofReal]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal
end

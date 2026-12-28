module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Barrier

/-! A moving family of separated probes is indexed by the list of
centers and polarizations, newest first. At each time the derivative
inserts one further probe and sums its possible polarizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

open MeasureTheory Module
open scoped Classical ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {ν : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} [Fintype ι] {s : List (E × ι)} {c B A δ a b t : ℝ} {M : ℕ}
    {G : List (E × ι) → ℝ → F}

def sites (s : List (E × ι)) := (s.map Prod.fst).toFinset

def History (c : ℝ) : List (E × ι) → Prop
  | [] => True
  | (y,_)::s => History c s ∧ Admits c (sites s) y

def density (A : ℝ) (s : List (E × ι)) := price (sites s) * A^(sites s).card

def addOne (G : List (E × ι) → ℝ → F) (s : List (E × ι)) (t : ℝ)
    (K : E → ι → ℝ) (y : E) : F := ∑ j, K y j • G ((y,j)::s) t

def Active (ν : Measure E) (c δ : ℝ) (s : List (E × ι)) (K : E → ι → ℝ) : Prop :=
  ∀ᵐ y ∂ν, (∑ j, |K y j|) ≤ δ ∧ (¬ Admits c (sites s) y → ∀ j, K y j = 0)

structure Hierarchy (ν : Measure E) (c A δ a b : ℝ) (G : List (E × ι) → ℝ → F) : Prop where
  initial : ∀ s, History c s → ‖G s 0‖ ≤ density A s * a
  rough : ∀ s, History c s → ∀ t ∈ Set.Icc (0:ℝ) 1, ‖G s t‖ ≤ density A s * b
  step : ∀ s, History c s → ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ K : E → ι → ℝ,
    Active ν c δ s K ∧ AEStronglyMeasurable (addOne G s t K) ν ∧
      HasDerivAt (G s) (∫ y, addOne G s t K y ∂ν) t

omit [NormedAddCommGroup E] [MeasurableSpace E] [Fintype ι] in
theorem sites_cons (s : List (E × ι)) (y : E) (j : ι) :
    sites ((y,j)::s) = insert y (sites s) := by simp [sites]

omit [MeasurableSpace E] [Fintype ι] in
theorem density_nonneg (hA : 0 ≤ A) (s : List (E × ι)) : 0 ≤ density A s :=
  mul_nonneg (price_pos _).le (pow_nonneg hA _)

theorem Active.dominated {K : E → ι → ℝ} {R : ℝ} (h : Active ν c δ s K)
    (hc : 0 < c) (hA : 0 ≤ A) (hr : 0 ≤ R)
    (g : ∀ y, Admits c (sites s) y → ∀ j, ‖G ((y,j)::s) t‖ ≤ density A ((y,j)::s) * R) :
    ∀ᵐ y ∂ν,
      (Admits c (sites s) y → ‖addOne G s t K y‖ ≤
        price (insert y (sites s)) * (δ * A^((sites s).card+1) * R)) ∧
      (¬ Admits c (sites s) y → addOne G s t K y = 0) := by
  filter_upwards [h] with y hy
  refine ⟨fun ha => ?_,fun hn => by simp [addOne,hy.2 hn]⟩
  let Q := price (insert y (sites s)) * A^((sites s).card+1) * R
  have hq : 0 ≤ Q := mul_nonneg (mul_nonneg (price_pos _).le (pow_nonneg hA _)) hr
  have hb (j : ι) : ‖K y j • G ((y,j)::s) t‖ ≤ |K y j| * Q := by
    rw [norm_smul,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa only [density,sites_cons,Finset.card_insert_of_notMem (ha.new hc)] using g y ha j
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun j _ => hb j).trans ?_)
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hy.1 hq).trans_eq (by unfold Q; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square.Energy
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Slope

/-! Positivity of the entrywise product of the two label matrices for a
finite graph, non-gaussianity/reconnect/product.md, equation (1), under the
condition on the transverse coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square

open MeasureTheory LeeYang
open QuantumFieldTheory.SpinField.Critical.Charge
open LayerBridge.Capacity (exchange continuous_exchange)
open scoped InnerProductSpace ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {Y I E : Type} [Fintype I] [Fintype E]
  {turn : Y → Y → Disc i j × Disc i j → Disc i j × Disc i j} {good : Set (Disc i j × Disc i j)}
  (u v : E → I) (J : E → ℝ)

/-- The weighted reading of two independent copies. -/
def density (i j : Fin N) (f : I → ℝ) (o : I) (s : (I → Spin N) × (I → Spin N)) : ℝ :=
  reading f o (fun a => coord i j (s.1 a)) (fun a => coord i j (s.2 a)) *
    Real.exp (exchange u v J s.1 + exchange u v J s.2)

theorem continuous_density (f : I → ℝ) (o : I) : Continuous (density u v J i j f o) := by
  have h1 (a : I) : Continuous fun s : (I → Spin N) × (I → Spin N) => coord i j (s.1 a) :=
    (continuous_coord i j).comp ((continuous_apply a).comp continuous_fst)
  have h2 (a : I) : Continuous fun s : (I → Spin N) × (I → Spin N) => coord i j (s.2 a) :=
    (continuous_coord i j).comp ((continuous_apply a).comp continuous_snd)
  have he := continuous_exchange u v J N
  unfold density reading
  fun_prop

/-- The reading in terms of the labels. -/
def mark (f : I → ℝ) (o : I) (q : I → Disc i j × Disc i j) (x y : I → Label Y) : ℝ :=
  (middle (q o) + unit ((x o).1*(y o).1) * spread (q o))^2 *
    (feature f (fun a => discRadius (q a).1 * discRadius (q a).2) o (fun a => (x a).2.1) *
      conj (feature f (fun a => discRadius (q a).1 * discRadius (q a).2) o fun a => (y a).2.1)).re

variable [Group Y] [TopologicalSpace Y] [MeasurableSpace Y] {ν : Measure Y}

theorem density_pattern (h : i ≠ j) (hb : IsBlock ν turn good) (f : I → ℝ) (o : I)
    (q : I → Disc i j × Disc i j) (x y : I → Label Y) :
    density u v J i j f o (pattern h turn x y q) =
      mark f o q x y * Real.exp (kernel u v J turn q x y) := by
  rw [density,energy_pattern u v J h hb]
  congr 1
  have h1 (a : I) : coord i j ((pattern h turn x y q).1 a) =
      (discRadius (flip ((x a).1*(y a).1) (q a)).1 : ℂ) * (((x a).2.1/(y a).2.1 : Circle) : ℂ) := by
    simp only [pattern,site,coord_joinSpin,radius_congr (hb.first _ _ _)]
  have h2 (a : I) : coord i j ((pattern h turn x y q).2 a) =
      (discRadius (flip ((x a).1*(y a).1) (q a)).2 : ℂ) * (((x a).2.1*(y a).2.1 : Circle) : ℂ) := by
    simp only [pattern,site,coord_joinSpin,radius_congr (hb.second _ _ _)]
  simp only [h1,h2]
  rw [reading_phase f (fun a => discRadius (flip ((x a).1*(y a).1) (q a)).1)
    (fun a => discRadius (flip ((x a).1*(y a).1) (q a)).2) o (fun a => (x a).2.1)
    (fun a => (y a).2.1)]
  simp only [radius_mul]
  rw [radius_first,mark]

theorem mark_split (hb : IsBlock ν turn good) (f : I → ℝ) (o : I) {q : I → Disc i j × Disc i j}
    (hq : ∀ a, q a ∈ good) : Split (mark (Y := Y) f o q) := by
  let c (a : I) := discRadius (q a).1 * discRadius (q a).2
  have hs := spread_nonneg hb (hq o)
  have hm := middle_nonneg (q o)
  have h1 : Continuous fun x : I → Label Y => unit (x o).1 :=
    continuous_unit.comp (by fun_prop)
  have h2 : Continuous fun x : I → Label Y => feature f c o fun a => (x a).2.1 :=
    (continuous_feature f c o).comp (by fun_prop)
  have h3 := ((Split.const (X := I → Label Y) (add_nonneg (sq_nonneg (middle (q o)))
    (sq_nonneg (spread (q o))))).add ((Split.single h1).smul
      (mul_nonneg zero_le_two (mul_nonneg hm hs)))).mul (Split.pair h2)
  convert h3 using 3 with x y
  have hu := unit_mul_self ((x o).1*(y o).1)
  rw [mark]
  congr 1
  rw [unit_mul] at hu ⊢
  linear_combination spread (q o)^2 * hu

variable [IsTopologicalGroup Y] [SecondCountableTopology Y] [BorelSpace Y]
  [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [CompactSpace Y]

theorem density_nonneg (h : i ≠ j) (hb : IsBlock ν turn good) (hJ : 0 ≤ J) (f : I → ℝ) (o : I) :
    0 ≤ ∫ s, density u v J i j f o s ∂(prior I N).prod (prior I N) := by
  refine integral_pattern_nonneg h hb (continuous_density u v J f o) fun q hq => ?_
  simp only [density_pattern u v J h hb]
  exact (kernel_split u v J hb hJ hq).integral_nonneg (labels I ν) (mark_split hb f o hq)

omit [Fintype E] in
theorem integral_density (H : (I → Spin N) → ℝ) (hH : Continuous H) (f : I → ℝ) (o : I) :
    ∑ a, ∑ b, f a * f b * (mean H (fun σ => (coord i j (σ a) * conj (coord i j (σ b))).re) *
      mean H (fun σ => (coord i j (σ o)^2 * conj (coord i j (σ a)) * conj (coord i j (σ b))).re)) =
    (∫ s : (I → Spin N) × (I → Spin N),
      reading f o (fun a => coord i j (s.1 a)) (fun a => coord i j (s.2 a)) *
        Real.exp (H s.1 + H s.2) ∂(prior I N).prod (prior I N)) / (partition H)^2 := by
  have hz (a : I) : Continuous fun σ : I → Spin N => coord i j (σ a) :=
    (continuous_coord i j).comp (continuous_apply a)
  let A (a b : I) (σ : I → Spin N) := (coord i j (σ a) * conj (coord i j (σ b))).re * Real.exp (H σ)
  let B (a b : I) (σ : I → Spin N) :=
    (coord i j (σ o)^2 * conj (coord i j (σ a)) * conj (coord i j (σ b))).re * Real.exp (H σ)
  have hA (a b : I) : Continuous (A a b) := by unfold A; fun_prop
  have hB (a b : I) : Continuous (B a b) := by unfold B; fun_prop
  have hi (a b : I) : Integrable (fun s : (I → Spin N) × (I → Spin N) =>
      f a * f b * (B a b s.1 * A a b s.2)) ((prior I N).prod (prior I N)) :=
    (((hB a b).comp continuous_fst).mul ((hA a b).comp continuous_snd)).const_mul _
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (s : (I → Spin N) × (I → Spin N)) :
      reading f o (fun a => coord i j (s.1 a)) (fun a => coord i j (s.2 a)) *
        Real.exp (H s.1 + H s.2) = ∑ a, ∑ b, f a * f b * (B a b s.1 * A a b s.2) := by
    rw [reading,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [A,B,Real.exp_add]
    ring
  simp only [he]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b,Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hi a b,Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul,integral_prod_mul]
  simp only [mean,A,B]
  ring

theorem block_nonneg (h : i ≠ j) (hb : IsBlock ν turn good) (hJ : 0 ≤ J) (f : I → ℝ) (o : I) :
    0 ≤ ∑ a, ∑ b, f a * f b *
      (mean (exchange (N := N) u v J) (fun σ => (coord i j (σ a) * conj (coord i j (σ b))).re) *
        mean (exchange (N := N) u v J) (fun σ =>
          (coord i j (σ o)^2 * conj (coord i j (σ a)) * conj (coord i j (σ b))).re)) := by
  rw [integral_density _ (continuous_exchange u v J N)]
  exact div_nonneg (density_nonneg u v J h hb hJ f o) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square
end

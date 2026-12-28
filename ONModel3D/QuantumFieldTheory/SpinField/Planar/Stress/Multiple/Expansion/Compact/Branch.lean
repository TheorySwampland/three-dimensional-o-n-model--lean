module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Packed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Schedule

/-! Tracking the new pair of legs when expanding one stress. A physical
half-width is converted to a coordinate displacement by division by
the length of a face diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter
open scoped Topology ContDiff

open Fixed Fixed.Construction
open Fixed.Shell.Visitor (sites points width)

variable {m n : ℕ} {a : ℕ → Spacing} {t : ℝ}

def side (t : ℝ) : ℝ := t / Real.sqrt 2

theorem side_pos (ht : 0 < t) : 0 < side t := div_pos ht (by positivity)

theorem side_eq (t : ℝ) : Real.sqrt 2 * side t = t := by
  rw [side, mul_div_cancel₀ _ (by positivity)]

def radii {k : ℕ} (w : Fin k → ℝ) (b : Spacing) : Fin k → ℕ+ :=
  fun i => width (side (w i)) b

def repeatIndex (j : Fin n) (s : Fin m → Fin n) : Fin (m+2) → Fin n :=
  Fin.cons j (Fin.cons j s)

theorem select_sites (r : ℕ+) (i : Insertion.Radial.Index) (v : Fin n → Site) (j : Fin n)
    (s : Fin m → Fin n) (o : Fin m → Site) :
    sites r (v j, v ∘ s + o) i = v ∘ repeatIndex j s + sites r (0,o) i := by
  funext k
  refine Fin.cases ?_ (fun q => Fin.cases ?_ (fun _ => ?_) q) k <;>
    simp [sites, repeatIndex, sub_eq_add_neg]

theorem select_pair (t : ℝ) (i : Insertion.Radial.Index) (v : Config 2 n) (j : Fin n)
    (s : Fin m → Fin n) (z : Config 2 m) :
    pair t (v j, v ∘ s + z) i = v ∘ repeatIndex j s + pair t (0,z) i := by
  funext k
  refine Fin.cases ?_ (fun q => Fin.cases ?_ (fun _ => ?_) q) k <;>
    simp [pair, repeatIndex, sub_eq_add_neg]

theorem sites_limit (ha : Vanishing a) (ht : 0 < t) {o : ℕ → Fin m → Site}
    {z : Config 2 m} (ho : Tendsto (fun j => position (a j) ∘ o j) atTop (𝓝 z))
    (i : Insertion.Radial.Index) :
    Tendsto (fun j => position (a j) ∘ sites (width (side t) (a j)) (0,o j) i)
      atTop (𝓝 (pair t (0,z) i)) := by
  have hzero (b : Spacing) : position b 0 = 0 := by funext j; simp [position]
  have hq : Tendsto (fun j => Shell.Visitor.locate (a j) (0,o j)) atTop (𝓝 (0,z)) := by
    simp only [Shell.Visitor.locate, hzero]
    exact tendsto_const_nhds.prodMk_nhds ho
  have hr := Shell.Visitor.spread_tendsto ha (side_pos ht)
  have he := Shell.Visitor.tendsto_sites (q := fun j => (0,o j)) hr hq i
  rw [← pair_visitor, side_eq] at he
  exact he

theorem coefficient_limit (ha : Vanishing a) (ht : 0 < t) (Δ B : ℝ)
    (A : Tensor) (i : Insertion.Radial.Index) :
    Tendsto (fun j => Insertion.Radial.coefficient Δ B
      (Real.sqrt 2 * (Gap.spread (a j) (width (side t) (a j))).val) A i) atTop
      (𝓝 (Insertion.Radial.coefficient Δ B t A i)) := by
  have hr := (Shell.Visitor.spread_tendsto ha (side_pos ht)).const_mul (Real.sqrt 2)
  rw [side_eq] at hr
  have hh := (hr.const_mul 2).rpow_const (p := 2 * Δ - 3) (Or.inl (by positivity))
  exact ((hh.div_const 2).const_mul (-(3 * Δ) / (8 * Real.pi * B))).mul_const (weight A i.1 i.2.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Branch

/-! At fixed positive widths the full lattice product and all its
differences converge by expanding one pair at a time. The exterior
word can already contain pairs whose centers move together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter
open scoped Topology ContDiff

open Fixed Fixed.Construction
open NonGaussian Scaling MeasureTheory QFTInfra.Field.CorrelationFunction
open Fixed.Construction.ContactGrid
open Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Fixed.Shell.Visitor (physical labels sites points width)
open Insertion.Radial (dir)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {m n k : ℕ} {a : ℕ → Spacing}

variable {w : Fin k → ℝ} {o : ℕ → Fin m → Site} {d : Config 2 m}
    {x : Config 2 n}

theorem observed_matched (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a)
    (A : Fin k → Tensor) (l : Fin m → Fin 2) (B : ℝ)
    (b : Fin k → Fin n) (s : Fin m → Fin n)
    (hw : ∀ i, 0 < w i)
    (ho : Tendsto (fun j => position (a j) ∘ o j) atTop (𝓝 d))
    (hc : Clear (x ∘ b) w (x ∘ s + d)) :
    Matched a (fun j v => observed ν z Δ B (a j) (radii w (a j)) A l
      (v ∘ b) (v ∘ s + o j))
      (fun v => split K Δ B k A (v ∘ b) w m l (v ∘ s + d)) x := by
  induction k generalizing m with
  | zero =>
    rw [Clear] at hc
    simp only [observed_zero, split]
    exact (magnetic_matched hν hS h ha l hc).pullback ha ho
  | succ k ih =>
    rw [Clear] at hc
    have ht : ∀ i, 0 < (Fin.tail w : Fin k → ℝ) i := fun i => hw i.succ
    have hp (i : Insertion.Radial.Index) :
        Clear (x ∘ Fin.tail b) (Fin.tail w) (x ∘ repeatIndex (b 0) s + pair (w 0) (0,d) i) := by
      rw [← select_pair]
      exact hc i
    have hi (i : Insertion.Radial.Index) := ih (Fin.tail A) (labels l i)
      (Fin.tail b) (repeatIndex (b 0) s) ht (sites_limit ha (hw 0) ho i) (hp i)
    have he := Matched.sum (c := fun j i => Insertion.Radial.coefficient Δ B
      (Real.sqrt 2 * (Gap.spread (a j) (width (side (w 0)) (a j))).val) (A 0) i)
      (d := Insertion.Radial.coefficient Δ B (w 0) (A 0)) hi
      (coefficient_limit ha (hw 0) Δ B (A 0))
    simp only [observed_succ, split, Function.comp_apply, select_sites, select_pair]
    exact he

theorem lattice_matched (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a)
    (A : Fin k → Tensor) (l : Fin m → Fin 2) (B : ℝ) (hw : ∀ i, 0 < w i)
    {p : Config 2 (k+m)} (hc : Clear (p ∘ Fin.castAdd m) w (p ∘ Fin.natAdd k)) :
    Matched a (fun j => lattice ν z Δ B (a j) (radii w (a j)) A l)
      (packed K Δ B A w l) p := by
  have hp := observed_matched (x := p) hν hS h ha A l B (Fin.castAdd m)
    (Fin.natAdd k) hw (position_fixed ha (0 : Fin m → Site)) (by rwa [add_zero])
  simp only [add_zero] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact
end

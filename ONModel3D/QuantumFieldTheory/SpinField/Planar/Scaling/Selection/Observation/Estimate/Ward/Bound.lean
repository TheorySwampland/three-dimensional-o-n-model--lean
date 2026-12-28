module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Signed

/-! # The main and cutoff reference Ward estimates on the true lattice -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ}
    {a : Spacing} {B : ℝ} {U : Discrete.Raw}
    {l : Fin n → Fin 2} {x : Fin n → Site}

open Discrete (Window)
open Discrete.Cover (Layout cut)

variable {m M : ℕ} {H : (Fin n → Site) → ℕ} {W : Window n}
    {X : Finset (Fin n → Site)} {w : (Fin n → Site) → ℝ}

variable {E : ℝ} {s : Spacing} {p : RealTest} {q : ℕ}

theorem bound_iff (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B)
    (hw : ∀ x, w x ≠ 0 → x ∈ X)
    (h : ∀ x ∈ X, Layout m (H x) M x)
    (hc : ∀ x ∈ X, W.χ x = cut m M x) (hv : ∀ x ∈ X, W.v x = flow a (H x) x)
    (l : Fin n → Fin 2) :
    |∑ x ∈ X, w x * (velocity ν l x - Tail.gradient ν a U l W x)| ≤ E ↔
      |total ν a U l w H M| ≤ 2 * a.val * E := by
  have ha := mul_pos two_pos (show 0 < a.val from a.property)
  rw [← weighted hν hU hw h hc hv l,abs_mul,abs_of_pos ha,mul_le_mul_iff_right₀ ha]

theorem word_bound (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (i : Separate.Test)
    {W : Window i.n} {H : (Fin i.n → Site) → ℕ}
    (h : ∀ x ∈ Tail.points ν a i, Layout m (H x) M x)
    (hc : ∀ x ∈ Tail.points ν a i, W.χ x = cut m M x)
    (hv : ∀ x ∈ Tail.points ν a i, W.v x = flow a (H x) x)
    (he : |total ν a U i.l (weight ν a i.f) H M| ≤ 2 * a.val * E) :
    |∑ x ∈ Tail.points ν a i, weight ν a i.f x *
      (velocity ν i.l x - Tail.gradient ν a U i.l W x)| ≤ E :=
  (bound_iff hν hU (fun _ hx => Tail.mem_points.mpr hx) h hc hv i.l).mpr he

theorem pair_mem (hq : 0 < q) {x : Fin 2 → Site} (hx : Tail.pairWeight ν a s p q x ≠ 0) :
    x ∈ Tail.nodes ν a s p q :=
  Tail.mem_nodes.mpr ⟨right_ne_zero_of_mul hx,Contact.separated hq (left_ne_zero_of_mul hx)⟩

theorem pair_bound (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (hq : 0 < q)
    {W : Window 2} {H : (Fin 2 → Site) → ℕ}
    (h : ∀ x ∈ Tail.nodes ν a s p q, Layout m (H x) M x)
    (hc : ∀ x ∈ Tail.nodes ν a s p q, W.χ x = cut m M x)
    (hv : ∀ x ∈ Tail.nodes ν a s p q, W.v x = flow a (H x) x)
    (he : |total ν a U (fun _ => 0) (Tail.pairWeight ν a s p q) H M| ≤ 2 * a.val * E) :
    |∑ x ∈ Tail.nodes ν a s p q, Tail.pairWeight ν a s p q x *
      (velocity ν (fun _ => 0) x - Tail.gradient ν a U (fun _ => 0) W x)| ≤ E :=
  (bound_iff hν hU (fun _ => pair_mem hq) h hc hv (fun _ => 0)).mpr he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end

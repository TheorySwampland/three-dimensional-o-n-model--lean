module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Realize.Near.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Path
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Family.Joint

/-!
# Uniform mirror bounds for symmetric stress tests

Expand a symmetric polarization before estimating the reflection norm.
The support of each component fits in the same cube, so the bound
also holds for every mirror farther away.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_vanishing)
open Shell.Visitor (Schedule physical width Compatible)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {m : ℕ} {u t : ℝ} {q : Fin 3 × Fin 3}

namespace Realize.Near

open Shell (mirror mirror_nonneg mirror_smul)
open Displacement (InBox inBox_bounded mirror_antitone)

def difference (z : Spacing → Spacing) (Δ B : ℝ) (k : ℕ) (r w : ℕ+) (A : Tensor) :
    Observable := physical Δ B z (mesh k) r A - physical Δ B z (mesh k) w A

theorem expansion (z : Spacing → Spacing) (Δ B : ℝ) (k : ℕ) (r w : ℕ+)
    {A : Tensor} (ha : A.IsSymm) :
    difference z Δ B k r w A =
      ∑ q : Fin 3 × Fin 3, (A q.1 q.2 / 2) • difference z Δ B k r w (Insertion.pair q) := by
  funext ξ
  simp only [difference, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib]
  rw [Infinity.physical_expansion Δ B z _ r ξ ha, Infinity.physical_expansion Δ B z _ w ξ ha]

theorem support (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) (k : ℕ) {r w : ℕ+} {s : ℕ} (hr : r.val ≤ s) (hw : w.val ≤ s) (A : Tensor) :
    InBox ν s (difference z Δ B k r w A) := by
  have hb (m : ℕ+) : InBox ν m.val (physical Δ B z (mesh k) m A) :=
    inBox_bounded ν (IsBoundedObservable.of_continuous (Shell.Visitor.physical_continuous ..))
      (Shell.Visitor.physical_local ..)
  exact ((hb r).enlarge hr).sub ((hb w).enlarge hw)

theorem bound (hν : IsFreeBoundaryState betaChi ν) (z : Spacing → Spacing) (Δ B : ℝ)
    (k : ℕ) {r w : ℕ+} {s d : ℕ} (hr : r.val ≤ s) (hw : w.val ≤ s) (hd : s ≤ d)
    {A : Tensor} {L : ℝ} (ha : A.IsSymm) (hL : ∀ i j, |A i j| ≤ L) :
    mirror ν (difference z Δ B k r w A) d ≤
      ∑ q : Fin 3 × Fin 3, L / 2 * mirror ν (difference z Δ B k r w (Insertion.pair q)) s := by
  refine (mirror_antitone hν (support ν z Δ B k hr hw A) le_rfl hd).trans ?_
  rw [expansion z Δ B k r w ha]
  refine (Displacement.sum_le hν (fun q _ =>
    (support ν z Δ B k hr hw (Insertion.pair q)).smul (A q.1 q.2 / 2))).trans ?_
  refine Finset.sum_le_sum fun q _ => ?_
  rw [mirror_smul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hL _ _) (by norm_num))
    (mirror_nonneg ..)

end Realize.Near

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end

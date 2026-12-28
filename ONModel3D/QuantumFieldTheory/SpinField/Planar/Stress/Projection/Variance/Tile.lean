module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Variance.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Ring

/-!
# A finite-index spatial estimate

The coarse directions need only span a lattice containing the indicated
integer multiple of the cubic lattice. Split the coefficients by residues.
No pairwise independence of different residue classes is required.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Spatial

open MeasureTheory ProbabilityTheory Finset
open QFTInfra.LatticeMaximalCorrelation

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)} [IsFiniteMeasure μ]
    {F G : Configuration S → ℝ} {N p : ℕ} {n : Normal}

open StatisticalMechanics.PhaseDiagram.Pressure (box_card box_mem_iff)

def Covers (L : ℕ) (v w a : Site) : Prop :=
  ∀ x : Site, ∃ i j k : ℤ, L • x = i • v + (j • w + k • a)

private def residue (L : ℕ) (x : Site) : Site := fun i => x i % L

private theorem residue_mem {L : ℕ} (hL : 0 < L) (x : Site) : residue L x ∈ box L := by
  rw [box_mem_iff]
  intro i
  unfold residue
  exact ⟨(neg_nonpos.mpr (Int.natCast_nonneg _)).trans
    (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hL.ne')),
    (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hL)).le⟩

theorem UniformGrid.full {v w a : Site} {L : ℕ}
    (h : UniformGrid μ v w a F) (hc : Covers L v w a)
    (hμ : IsReflectionPositiveState μ) (hF : MemLp F 2 μ) (hL : 0 < L)
    (Y : Finset Site) (q : Site → ℝ) :
    variance (∑ x ∈ Y, q x • shift x F) μ ≤
      (2 * (L : ℝ) + 1)^3 * (1024 * variance F μ * ∑ x ∈ Y, q x ^ 2) := by
  let Z (b : Site) := Y.filter (fun x => residue L x = b)
  let H (b : Site) := ∑ x ∈ Z b, q x • shift x F
  have hz (b : Site) : ∀ x ∈ Z b, ∃ i j k : ℤ, x = b + (i • v + (j • w + k • a)) := by
    intro x hx
    obtain ⟨i,j,k,he⟩ := hc (fun l => x l / L)
    refine ⟨i,j,k,?_⟩
    rw [← (mem_filter.mp hx).2, ← he]
    funext l
    simp only [residue, Pi.add_apply, nsmul_eq_mul]
    exact (Int.emod_add_mul_ediv _ _).symm
  have hu (b : Site) : MemLp (H b) 2 μ :=
    memLp_finsetSum' _ fun x _ => (mem_shift hμ x hF).const_smul _
  have hf (x) (_ : x ∈ Y) := residue_mem hL x
  have hsum : (∑ b ∈ box L, variance (H b) μ) ≤
      1024 * variance F μ * ∑ x ∈ Y, q x ^ 2 := by
    rw [← sum_fiberwise_of_maps_to (g := residue L) hf, mul_sum]
    exact sum_le_sum fun b _ => h.coset hμ hF (hz b) q
  rw [← sum_fiberwise_of_maps_to (g := residue L) hf]
  refine (variance_triangle (R := box L) (U := H) (fun b _ => hu b)).trans ?_
  rw [box_card]
  push_cast
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Spatial
end

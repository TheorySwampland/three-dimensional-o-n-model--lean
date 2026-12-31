module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement.Oscillation

/-! Choose the allowed displacement fraction before fixing a thermal row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Stress Filter
open Stress.Fixed.Construction.Mesh.Root.Pulse.Far
open NonGaussian (betaChi)
open Length.Weak (level level_pos)
open Heated.Insertion (Base)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {t ε M : ℝ}

private theorem scale {A B C D L N F U : ℝ}
    (hM : 0 < M) (hA : 0 < A) (hC : 0 < C) (hD : 0 < D) (hN : 0 < N) (hU : 0 < U)
    (hε : 0 < ε) (hL : F^4 ≤ C*L^4)
    (hB : B = ε/(32*M^2*A^3*D*C)) :
    32*M^2*N*(A*F)^3*(B*F)*(D*U) ≤ ε*L^4*U*N := by
  subst B
  exact (le_of_eq (by field_simp : 32*M^2*N*(A*F)^3*(ε/(32*M^2*A^3*D*C)*F)*(D*U) =
    ε*U*N/C * F^4)).trans ((mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq
      (by field_simp))

theorem modulus (b : Base ν S hS p) (ht : 0 < t) (hM : 0 < M) (hε : 0 < ε) :
    ∃ θ > (0:ℝ), ∀ n r l : ℕ, 1 ≤ l → 32*l ≤ r → r ≤ n →
    t*n ≤ (r:ℝ) → (l:ℝ) ≤ θ*r →
    let β := temperature betaChi (Unit.T ν) n 1
    (n:ℝ) * m β ≤ 1 → ∀ μ q R N, Data β μ q R M N →
      ∀ x y z, Inside R R (Mark.centers x y z) (fun _ => r) → ∀ j : Fin 3,
      ∀ u ∈ box l, ∀ v ∈ box l,
      |Mark.gap μ q z j (dipole x y) - Mark.gap μ q z j (dipole (x+u) (y+v))| ≤
        ε * level β n ^ 4 * Unit.p ν n * N := by
  obtain ⟨C,D,hC,hD,hunit⟩ := unit_bound b ht
  obtain ⟨H,hH,hprod⟩ := product_bound
  obtain ⟨A,hA,hspin⟩ := spin_bounds
  let B := ε/(32*(H*M)^2*A^3*D*C)
  obtain ⟨θ,hθ,hmove⟩ := hspin B (by unfold B; positivity)
  refine ⟨θ,hθ,?_⟩
  intro n r l hl hr hn htr hθ' β hm μ q R N d x y z hz j u hu v hv
  have hr' : 0 < r := by omega
  have hβ := Length.in_band d.row.band
  have he := hprod β ⟨hβ.1.le,hβ.2⟩ R d.large
  have hp : Product β r x y z _ (H*M) := he _ _ hM.le (expect_reader d.row R) d.plain _ _ _ _ hz
  have hq : Product β r x y z _ (H*(M*N)) := he _ _ (mul_pos hM d.positive).le d.reader d.marked _ _ _ _ hz
  rw [← mul_assoc H] at hq
  have h := hmove β μ d.row r l hl hr hθ' (Length.window_mono hβ hn hm)
  have hu' (w) (hw : w ∈ box l) (i : Fin 2) : Price β r (field w i) (A*level β r) :=
    ⟨continuous_field _ _,depends_field i (Cut.box_subset (by omega : l ≤ r) hw),(h w hw i).1⟩
  have hd (w) (hw : w ∈ box l) (i : Fin 2) :
      Price β r (field 0 i - field w i) (B*level β r) :=
    ⟨(continuous_field _ _).sub (continuous_field _ _),
      depends_sub i (Cut.box_subset (by omega : l ≤ r) hw),(h w hw i).2⟩
  obtain ⟨hL,hb⟩ := hunit n r hr' hn htr μ d.row
  have ha := oscillation hr' (expect_reader d.row R) d.reader hp hq (hb j)
    (hu' 0 (mem_box_norm.mpr (by simp))) (hu' u hu) (hu' v hv) (hd u hu) (hd v hv)
  exact ha.trans (scale (mul_pos hH hM) hA hC hD d.positive (Unit.p_pos b.free _) hε hL rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement

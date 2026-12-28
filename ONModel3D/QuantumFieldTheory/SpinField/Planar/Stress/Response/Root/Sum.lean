module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! Linearity of the localized pairing with the two magnetic legs and
identification of its linear term with the complete lattice sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Scaling


variable {ν : Grid.Law} {S : LatticeFamily} {X Y : Observable}
    {u : Test} {k n : ℕ} {A h : ℝ}

theorem packet_add (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hX : MemLp X 2 ν.toMeasure) (hY : MemLp Y 2 ν.toMeasure) (z : Spacing → Spacing)
    (b : Spacing) (x : Site) (u : Test) (h : ℝ) :
    Local.packet ν z b (X + Y) x u h =
      Local.packet ν z b X x u h + Local.packet ν z b Y x u h := by
  have hp := (Threshold.reflected hν).1.stationary x
  have hm : MemLp (Smoothing.pair z b u.left u.right u.compact_left u.compact_right h)
      2 ν.toMeasure :=
    (Smoothing.pair_continuous hS z b u.compact_left u.compact_right h).memLp_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [Local.packet, Pi.add_apply, add_mul]
  exact integral_add ((hX.comp_measurePreserving hp).integrable_mul hm)
    ((hY.comp_measurePreserving hp).integrable_mul hm)

theorem linear_memLp (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k : ℝ)) (hn : 0 < n)
    (hh : 0 < h) (hℓ : 4 ≤ n * h) (hM : 1 ≤ depth A h) (u : Test) (x : Site) :
    MemLp (linearArray ν W H k A u h n x) 2 ν.toMeasure := by
  have hl := (Grid.Net.valid_plan W H hν hk hℓ hM).local_bound hν (Signal.rate_pos _)
    ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)) hM
    (by positivity : 0 < (k : ℝ) ^ 3) (by positivity : 0 < (n:ℝ)*h)
  unfold linearArray contraction
  apply memLp_finsetSum
  intro i _
  apply memLp_finsetSum
  intro j _
  exact ((hl.state i j).1.const_mul ((n:ℝ)^3)).const_mul _

theorem linear_total (R : Local.Region u) (ν : Grid.Law) (z : Spacing → Spacing)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (A h : ℝ) (n : ℕ) :
    R.total ν z n h (linearArray ν W H k A u h n) =
      Smoothing.response ν z (Mesh.physical (Grid.Net.reading W ν H k)
        (fun _ => h) A) n u h := by
  unfold Smoothing.response Smoothing.evaluate
  rw [tsum_eq_sum (s := R.roots (mesh n))]
  · rfl
  · intro x hx
    have ho := mt (R.mem_roots (mesh n) x).mpr hx
    simp [strain_inactive R ho, contraction]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end

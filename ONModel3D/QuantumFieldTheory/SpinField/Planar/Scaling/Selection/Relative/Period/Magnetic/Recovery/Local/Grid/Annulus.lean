module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Grid.Box
import Mathlib.Tactic.Abel

/-! A full radial shell is a difference of nested finite strip
unions. This does not require integrability on the infinite exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid

open MeasureTheory Filter Set Critical
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open scoped Topology Classical

variable {m n B : ℕ} {R v : ℝ} {D : Finset Site} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def band (B R : ℝ) (n : ℕ) :=
  cube (R * B^(n+1)) \ cube (R * B^n)

theorem measurable_band (B R : ℝ) (n : ℕ) : MeasurableSet (band B R n) :=
  measurableSet_ball.diff measurableSet_ball

theorem band_eq (hB : Odd B) (hb : 1 < B) (hv : v ≤ 1/2) (h : D ⊆ box m)
    (n : ℕ) :
    band B (edge m) n = cut v D (level B m (n+1)) \ cut v D (level B m n) := by
  have hle : edge m ≤ edge m * (B:ℝ)^n := le_mul_of_one_le_right (edge_pos m).le
    (one_le_pow₀ (Nat.one_le_cast.mpr (Nat.one_le_of_lt hb)))
  ext x
  simp only [band,Set.mem_sdiff,cut,mem_inter_iff,level_eq hB]
  constructor
  · rintro ⟨hu,hl⟩
    refine ⟨⟨hu,complement hv h ?_⟩,fun he => hl he.1⟩
    exact fun he => hl (mem_cube.mpr ((mem_cube.mp he).trans_le hle))
  exact fun ⟨⟨hu,he⟩,hl⟩ => ⟨hu,fun hy => hl ⟨hy,he⟩⟩

theorem nesting (hB : Odd B) (hb : 1 < B) (n : ℕ) :
    cut v D (level B m n) ⊆ cut v D (level B m (n+1)) := by
  intro x hx
  refine ⟨mem_cube.mpr ((mem_cube.mp hx.1).trans_le ?_),hx.2⟩
  rw [level_eq hB,level_eq hB]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (Nat.one_le_cast.mpr (Nat.one_le_of_lt hb)) (Nat.le_succ _)) (edge_pos _).le

theorem band_sum (hB : Odd B) (hb : 1 < B) (hv : v ≤ 1/2) (h : D ⊆ box m)
    (f : Point 2 → E) (hf : ∀ i, IntegrableOn f (strip v D i)) (n : ℕ) :
    (∑ j ∈ Finset.range n, ∫ x in band B (edge m) j, f x) =
      (∑ i ∈ box (level B m n), ∫ x in strip v D i, f x) -
        ∑ i ∈ box m, ∫ x in strip v D i, f x := by
  rw [sum_box hv f _ hf,sum_box hv f _ hf]
  have hz : level B m 0 = m := by rw [level,pow_zero,mul_one]; omega
  induction n with
  | zero => rw [hz,Finset.range_zero,Finset.sum_empty,sub_self]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,band_eq hB hb hv h,
      setIntegral_sdiff (t := cut v D (level B m n))
        (measurableSet_ball.inter (measurable_outside v D))
        (cut_integrable hv (level B m (n+1)) hf) (nesting hB hb n)]
    abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid
end

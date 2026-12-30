module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Shape.Fit
import Mathlib.Tactic.Linarith

/-! The chosen grid realizes a complete course with equal drops in threshold exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Shape

open Filter Readout Stage
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical Topology

variable {K n i m M N B a b : ℕ} {j k : Fin (K^2+1)} {v : Parameters}
    {x : Grid K n}

namespace Board

variable {ζ : ℝ}

def course (h : Board x v m M N) (hB : 1 ≤ B) (hA : v.a = 100*(B:ℝ))
    (hn : 10*(B:ℝ) ≤ v.g*n) (hζ : 0 < ζ) (he : ζ*n = v.g)
    (hd : v.d ≤ 1/4) (hs : v.d^(5*v.g) ≤ 1/2) :
    Course v K B M n m (2*N) x.small (8*N) ζ where
  level := x.level v.g ζ
  fits := fun _ hi => h.fits hζ he hi
  advance := fun _ hi => h.advance hζ hi
  last := by
    change 2*v.g-ζ*n = v.g
    linarith only [he]
  rate := hA
  order := hB
  length := hn
  small := hd
  ratio := hs

end Board

/-- The order of the desired exceptional mass is chosen after the magnetic exponent. -/
theorem counts (B : ℕ) {g : ℝ} (hg : 0 < g) :
    ∃ K n : ℕ, ∃ ζ : ℝ, 100*(B:ℝ)+1 ≤ (K:ℝ)/20 ∧ 10*(B:ℝ) ≤ g*n ∧
      0 < ζ ∧ ζ ≤ g ∧ ζ*n = g := by
  obtain ⟨K,hK⟩ := exists_nat_gt (20*(100*(B:ℝ)+1))
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (10*(B:ℝ)/g))
  obtain ⟨hn₁,hn₂⟩ := max_lt_iff.mp hn
  have hn₀ := zero_lt_one.trans hn₁
  exact ⟨K,n,g/n,by linarith only [hK],
    ((div_lt_iff₀ hg).mp hn₂).le.trans_eq (mul_comm _ _),div_pos hg hn₀,
    div_le_self hg.le hn₁.le,div_mul_cancel₀ _ hn₀.ne'⟩

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end

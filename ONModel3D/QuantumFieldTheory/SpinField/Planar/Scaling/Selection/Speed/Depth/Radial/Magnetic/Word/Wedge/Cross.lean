module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Independent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the two-copy costs on one common record. Detection only uses a bound on the raw forecasts, so the large factor appears multiplied by the adjustable accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Finset Real WordJet PowerSeries TreeJet
open WordJet.Refine (wedge)
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {T : Kernel Ω J} {P : Kernel Ω I}
    {k n j : ℕ} {r δ M K χ η : ℝ} {u v : Direction}
    {f g : I → Direction}

variable {X Y : (I → Direction) → Direction} {a b : I → Direction}

theorem cross (h₁ : Matches Q P k r f X (η*M)) (h₂ : Matches Q P k r a X (η*(3*M)))
    (h₃ : Matches Q P k r g Y (η*M)) (h₄ : Matches Q P k r b Y (η*(3*M)))
    (hs : Q.Faithful P k r (tolerance k) η) (hM : 0 ≤ M)
    (hf : ∀ i, testNorm k r (f i) ≤ M) (hg : ∀ i, testNorm k r (g i) ≤ M)
    (ha : ∀ i, testNorm k r (a i) ≤ 3*M) (hb : ∀ i, testNorm k r (b i) ≤ 3*M)
    (hn : n ≤ k) :
    area Q P n r f g ≤ area Q P n r a b + 128*((k:ℝ)+1)*η*M^2 := by
  have hd₁ := h₁.close h₂ hs hM hf ha hn
  have hd₂ := h₃.close h₄ hs hM hg hb hn
  have hh := (fare_mono hn Q P r g).trans (fare_le Q P hg)
  have hu := (fare_mono hn Q P r a).trans (fare_le Q P ha)
  refine (compare Q P f g a b).trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul hd₁ hh (Q.fare_nonneg ..) ((Q.fare_nonneg ..).trans hd₁))
      (mul_le_mul hu hd₂ (Q.fare_nonneg ..) (by positivity))) zero_le_two).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Demand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Perturb all sparse records before fixing the forest. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries Critical Reference
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ} {x : X}
    {m t H : ℕ} {K : Channel (width m) A} {S : Finset Site} {u : Site}
variable {l : Filter ℕ} {N : ℕ → ℕ} {k B j : ℕ} {α δ r M : ℝ}

def StableLaw (K : Channel (width m) A) (B j k : ℕ) (r δ η : ℝ)
    (Q : Model (↥S → A)) :=
  ∀ {I : Type} [Fintype I] {P : Kernel (↥S → A) I} {n : ℕ},
    n ≤ B*j → Survey.Sensed K (j^B) n P.prob → Q.Faithful P k r δ η

theorem Production.stable (h : Production l N K U)
    (B k : ℕ) (ha : 0 < α) (hd : 0 < δ) (M : ℝ) :
    ∀ᶠ a in late l N, ∀ h : Baseline U a.1 (-(a.2:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
      ∀ S ⊆ box ⌈exp (B*(a.2:ℝ))⌉₊,
      StableLaw K B a.2 k (Arm.test α k a.2) δ (exp (-M*a.2)) (table h S x) := by
  obtain ⟨p,hp⟩ := exponent k ha hd (M/8)
  have hs := later_iff.mpr (h.sparse k (p+1) B 1 zero_lt_one)
  filter_upwards [hs,late_high.eventually hp] with w hw hv hb x hx S hS I _ P n hn hP
  refine Model.faithful _ _ (exp_pos _).le (test_le ha k _) hd (p := p) ?_
  have he := hw x hx S hS P.prob n hn hP
  rw [one_mul] at he
  rw [table_price]
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg (div_nonneg (exp_pos _).le hd.le) p)).trans
    (hv.trans_eq ?_)
  rw [← exp_natCast_mul,← exp_neg]
  push_cast
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end

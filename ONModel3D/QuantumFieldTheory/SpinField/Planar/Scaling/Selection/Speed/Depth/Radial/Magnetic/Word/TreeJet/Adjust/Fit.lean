module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Accuracy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same shifted clock fits all cut templates on the full size window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology



open Critical MeasureTheory NonGaussian Reference Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Mixing (mean)
open Network
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready Allowed Margin)
open Meet.Weight (threshold actual start)
variable {κ : Type} {F : Flow.Frame κ} {b : Book κ}
    {A : Type} [Fintype A] {m g N B : ℕ} {K : Channel (width m) A}
    {R ρ : Spacing} {α : ℝ}

open Magnetic.Word.Geometry (scene)
variable {l : Filter ℕ} {w J : ℕ → ℝ} {ℓ : ℝ}

theorem Geometry.fits [Fintype κ] (h : Geometry F b m g N B R ρ α)
    (hw : Meet.PositiveScale l w) (hc : Common l w J)
    (hl : l ≤ atTop) (hℓ : 0 < ℓ) (s₀ : ℝ) (a : ℕ) :
    ∀ᶠ n in l, ∀ t : F.Tone, F.size t ≤ Meet.Weight.threshold w J n →
      Tree.Fits R (time s₀ ℓ (n+a)) F.protect B (scene t) := by
  let s := s₀+(a:ℝ)*ℓ
  have h₁ := Cut.Lattice.window b.left (s₀ := s) hw hc hl hℓ h.protect h.large
    (show R.val ≤ 1 by linarith only [h.small])
    (show 2 ≤ R.val*F.protect by linarith only [h.room])
    (h.inner.trans_lt (div_lt_self R.property (by norm_num))) (Tree.scope F)
  have h₂ := ((Meet.Weight.separation hw hc.nonneg hc.room).2.1).bound one_pos
  filter_upwards [h₁,h₂] with n hn hs t ht
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hs
  have hx := Tree.drawing_within h.ratio t (ht.trans ((le_abs_self _).trans hs))
  rw [show time s₀ ℓ (n+a) = time s ℓ n by simp [time,s]; ring]
  exact (hn _ (Tree.valid_tone h.protect h.large F rfl h.ratio t) hx).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end

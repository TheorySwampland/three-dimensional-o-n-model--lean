module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Visit

/-! All atoms of all selected words fit simultaneously at every retained integer depth, including a fixed terminal shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target

open Critical MeasureTheory NonGaussian Filter Network
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Ready Accurate)
open Meet.Weight (actual threshold start)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ} {l : Filter ℕ}
    {w J : ℕ → ℝ} {B : ℕ} {s₀ ℓ ε : ℝ} {R : Spacing} {b : Book κ}

theorem accurate [Fintype κ] (hw : Meet.PositiveScale l w) (hc : Common l w J)
    (hl : l ≤ atTop) (hℓ : 0 < ℓ) (s₀ : ℝ) (a : ℕ)
    (hA : 32 ≤ F.protect) (hB : F.protect^2 < (B:ℝ)) (hF : F.ratio.val = (B:ℝ))
    (hR : R.val ≤ 1) (hRA : 2 ≤ R.val * F.protect) (hb : b.hi < R.val) :
    ∀ᶠ n in l, ∀ t : F.Tone, F.size t ≤ Meet.Weight.threshold w J n →
      ∀ j : ℕ, 1 ≤ j → j ≤ actual w J n → ∀ v, Ready ε t j v →
        ∃ δ ≥ (0:ℝ), δ * F.period ≤ (Signal.step F j).val ∧
          ∀ u ∈ v, Accurate R (time s₀ ℓ (n+a)) δ B (scene t) u := by
  let M := 2*log F.period
  let s := s₀+(a:ℝ)*ℓ
  have h₁ := Cut.Lattice.window b.left (s₀ := s) hw hc hl hℓ hA hB hR hRA hb (Tree.scope F)
  have h₂ := Magnetic.Word.Geometry.resolution hw hc hl hℓ s R B (Tree.scope F) M
  have h₃ := ((Meet.Weight.separation hw hc.nonneg hc.room).2.1).bound one_pos
  filter_upwards [h₁,h₂,h₃] with n hn hu hs t ht j hj hj' v hv
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hs
  have hx := Tree.drawing_within hF t (ht.trans ((le_abs_self _).trans hs))
  obtain ⟨hf,_⟩ := hn _ (Tree.valid_tone hA hB F rfl hF t) hx
  let δ := exp (-M * actual w J n)
  refine ⟨δ,(exp_pos _).le,?_,?_⟩
  · have hm : 0 ≤ M := mul_nonneg zero_le_two (log_pos F.period_gt).le
    have hd : δ ≤ exp (-M*j) := exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hj') (neg_nonpos.mpr hm))
    exact (mul_le_mul_of_nonneg_right hd F.period_pos.le).trans (unit_room F hj)
  intro u hv'
  rw [show time s₀ ℓ (n+a) = time s ℓ n by simp [time,s]; ring]
  exact (hu _ hx).accurate hf (exp_pos _).le _ (hv.safe.allowed _ hv')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Exact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Envelope

/-! The averaged cutoff converts determinant sums for the finite
exterior model and four first moment errors into total variation
of the stationary conditional forecasts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Reference Finset
open Critical Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Module MvPowerSeries
open UniqueCFT.Rigidity.Arc (complexSeries)
open WordJet (Direction testNorm)
open Profile (Realizes scalar)
open Density (mass Moments value)
open scoped Classical
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {ρ : MvPowerSeries (Fin r) ℝ →+* Direction} {φ : Terminal.Arc (Fin r)}
    {M : ℕ} {I : Type*} {N : I → ℕ}
    {Y : I → Signal.Mark → ℕ × Finset Site} {w : I → List Signal.Mark}
    {f : Fin 2 → A → ℝ} {D : ℝ}

variable (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ j ≤ M, PowerSeries.coeff j (φ (complexSeries _ (a.drift i))) = 0)
    (hV : ∀ i, sites v.K (Y i) (w i) ⊆ box (N i)) (hl : ∀ i, (w i).length = q)
    (hd : 1 ≤ D) (hf : ∀ c x, |f c x| ≤ D)

local notation "Wt" => fun i => mass (joint v.K (Y i) (w i)) v.q
local notation "Fc" => fun i o => conditional v.K (Y i) f (w i) ρ (Seed.source a) o

variable (u : ∀ i, Finset (Index (w i))) (l : ∀ i, Index (w i))
local notation "Row" => fun i => four v.K (Y i) f (w i) (u i) (l i) v.q
  (read ρ (Seed.source a) (sites v.K (Y i) (w i)))

open Meet.Reading.Orbit renaming weight → stageWeight

include hr ha hk hV hl hd hf in
theorem stability :
    ∃ C ≥ (0:ℝ), ∃ n, ∀ i, ∀ J : ℕ, ∀ h : sites v.K (Y i) (w i) ⊆ box (2*J),
    ∀ t ≥ (1:ℝ), ∀ p, AccurateAt a ρ M p J → ∀ R : ℝ, (∀ x : ℝ, stageWeight p J * x ≤ amount M q D → x ≤ R) →
      variation v.K (Y i) f (w i) ρ (Seed.source a) M (u i) (l i) ≤
      t^2 * (R + ∑ o, testNorm M 1 (divided v.K (Y i) f (w i) (u i) (l i) v.q
        (measure a ρ h) o)) + t⁻¹ * (C * stageWeight n (N i)) := by
  have hw := fun i o => (joint_positive (Y i) (w i) v o).le
  obtain ⟨C,hC,n,H⟩ := Four.average hw (row_cost hr ha hk hV hl hd hf u l)
  refine ⟨C,hC,n,?_⟩
  intro i J h t ht p hA R hR
  let Z := four v.K (Y i) f (w i) (u i) (l i) v.q (measure a ρ h)
  have h₁ := H i Z t ht
  have h₂ := replacements hr (Y i) (w i) (u i) (l i) h hA hd hf (hl i)
  have h₃ := hR _ h₂
  have hm := fun o => (joint_positive (Y i) (w i) v o).ne'
  have he (o) : Wt i o * testNorm M 1 (Row i o).residual =
      testNorm M 1 (error v.K (Y i) f (w i) ρ (Seed.source a) (u i) (l i) o) := by
    rw [residual_norm hr ha u l,mul_inv_cancel_left₀ (hm o)]
  simp only [he] at h₁
  refine h₁.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add h₃ (sum_le_sum fun o _ => ?_)) (sq_nonneg _)) le_rfl)
  dsimp only [Z]
  rw [four_det,WordJet.test_scale,abs_of_pos (inv_pos.mpr (joint_positive _ _ v _)),
    mul_inv_cancel_left₀ (hm o)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end

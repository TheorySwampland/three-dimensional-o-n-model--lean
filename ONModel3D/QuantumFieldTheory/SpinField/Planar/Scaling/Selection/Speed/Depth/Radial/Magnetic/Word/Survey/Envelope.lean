module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Deviation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Charge

/-! Truncate the forecast at a real level chosen after the window
size is known. The loss above that level is one polynomial times the
inverse level, uniformly over the requested replacement. -/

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

def variation {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) (f : Fin 2 → A → ℝ) (w : List Signal.Mark)
    {ι : Type} (ρ : MvPowerSeries ι ℝ →+* Direction)
    (p : Letter.Pattern A → MvPowerSeries ι ℝ) (M : ℕ) (u : Finset (Index w)) (l : Index w) :=
  ∑ o, testNorm M 1 (error K Y f w ρ p u l o)

private theorem split_bound {t x y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    x * y ≤ t * y + t⁻¹ * (x^2 * y) := by
  rw [← mul_assoc,← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hy
  rw [← sub_le_iff_le_add',le_inv_mul_iff₀ ht]
  nlinarith [sq_nonneg (x-t),sq_nonneg x,sq_nonneg t]

open Meet.Reading.Orbit renaming weight → stageWeight
include hr ha hk hV hl hd hf

theorem envelope (u : ∀ i, Finset (Index (w i))) (l : ∀ i, Index (w i)) :
    ∃ C ≥ (0:ℝ), ∃ d, ∀ i, ∀ t > (0:ℝ),
      charge v.K (Y i) f (w i) ρ (Seed.source a) M (u i) (l i) ≤
        t * variation v.K (Y i) f (w i) ρ (Seed.source a) M (u i) (l i) +
        t⁻¹ * (C * stageWeight d (N i)) := by
  let F := fun i o => testNorm M 1 (forecast v.K (Y i) f (w i) ρ (Seed.source a) (u i) o)
  let E := fun i o => testNorm M 1 (error v.K (Y i) f (w i) ρ (Seed.source a) (u i) (l i) o)
  have hw := fun i o => (joint_positive (Y i) (w i) v o).le
  have h₁ := forecasts hr ha hk hV hl hd hf u
  have h₂ := deviation hr ha hk hV hl hd hf u l
  obtain ⟨C,hC,d,h⟩ := (h₁.pow 2).mul hw h₂ 1
  refine ⟨C,hC,d,fun i t ht => ?_⟩
  have hb : ∑ o, F i o ^ 2 * E i o ≤ C * stageWeight d (N i) := by
    refine le_trans (sum_le_sum fun o _ => ?_) (h i)
    have hm := joint_positive (Y i) (w i) v o
    change F i o ^ 2 * E i o ≤ Wt i o * |F i o ^ 2 * ((Wt i o)⁻¹ * E i o)|^1
    rw [pow_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hm.le)
    rw [mul_left_comm (Wt i o),mul_inv_cancel_left₀ hm.ne']
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ht.le)))
  rw [variation,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun o _ => split_bound ht (apply_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end

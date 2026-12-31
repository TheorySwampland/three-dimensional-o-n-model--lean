module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Weighted

/-! The forecast on an individual record has every fixed moment
after normalization by the true mass of that record. The reciprocal is
formed only for a series with constant coefficient one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density

open Reference Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open MeasureTheory Filter Finset
open LocalTest (regular regular_moment times)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Local.Control renaming Bound → RegularBound
open Insertion (moment moment_nonneg moment_zero moment_add moment_product moment_step)
open scoped Classical Topology ENNReal


open Critical Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Module MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet QuotientRing read_box complexSeries)
open WordJet (Direction)
open Profile (Realizes scalar)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {ρ : MvPowerSeries (Fin r) ℝ →+* Direction} {φ : Terminal.Arc (Fin r)}
    {M : ℕ}
variable {I : Type*} {N : I → ℕ} {X : I → Type} [∀ i, Fintype (X i)]
  {V : I → Finset Site} {P U : ∀ i, X i → (↥(V i) → A) → ℝ} {D : ℝ}

theorem scaled (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ j ≤ M, PowerSeries.coeff j (φ (complexSeries _ (a.drift i))) = 0)
    (hV : ∀ i, V i ⊆ box (N i)) (hP : ∀ i, ChannelBound (P i))
    (hm : ∀ i o, 0 < mass (P i) v.q o)
    (hd : 0 < D) (hu : ∀ i o x, |U i o x| ≤ D * P i o x) :
    Moments N (fun i => mass (P i) v.q)
      (fun i o => WordJet.testNorm M 1 (value v.q ρ (Seed.source a) (P i) (U i) o)) := by
  let Y := fun i (o : X i) x => D⁻¹ * U i o x
  have hy (i) (o : X i) x : |Y i o x| ≤ P i o x := by
    rw [show Y i o x = D⁻¹ * U i o x from rfl,abs_mul,abs_of_pos (inv_pos.mpr hd)]
    exact (inv_mul_le_iff₀ hd).mpr (hu i o x)
  have hc := weighted hr ha hk hV hP hm hy
  have ht := Moments.constant (N := N) (fun i => (hP i).total_mass v.q) D
  exact (ht.mul (fun i o => (hm i o).le) hc).mono (fun i o => (hm i o).le) fun i o => by
    have he : Profile.scalar (Seed.source a) (U i o) =
        algebraMap ℝ _ D * Profile.scalar (Seed.source a) (Y i o) := by
      rw [Profile.scalar,Profile.scalar,mul_sum]
      refine sum_congr rfl fun x _ => ?_
      dsimp only [Y]
      rw [← mul_assoc,← map_mul,mul_inv_cancel_left₀ hd.ne']
    rw [value,value,he,map_mul ρ,hr.constant,mul_left_comm,WordJet.test_scale,abs_of_pos hd]

omit [∀ i, Fintype (X i)] in
theorem initial (hr : Realizes ρ φ) (ha : IsLocalHom φ) (i) (o : X i)
    (hm : 0 < mass (P i) v.q o) :
    PowerSeries.constantCoeff (value v.q ρ (Seed.source a) (P i) (P i) o) = 1 := by
  rw [value,map_mul,PowerSeries.constantCoeff_C,← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    hr.initial ha,Survey.scalar_origin]
  exact inv_mul_cancel₀ hm.ne'

theorem prediction (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ j ≤ M, PowerSeries.coeff j (φ (complexSeries _ (a.drift i))) = 0)
    (hV : ∀ i, V i ⊆ box (N i)) (hP : ∀ i, ChannelBound (P i))
    (hm : ∀ i o, 0 < mass (P i) v.q o)
    (hd : 0 < D) (hu : ∀ i o x, |U i o x| ≤ D * P i o x) :
    Moments N (fun i => mass (P i) v.q)
      (fun i o => WordJet.testNorm M 1
        ((ρ (scalar (Seed.source a) (P i o)))⁻¹ * ρ (scalar (Seed.source a) (U i o)))) := by
  have h₀ := fun i o => (hm i o).le
  have h₁ := fun i => (hP i).total_mass v.q
  have hx := weighted hr ha hk hV hP hm
    (fun i o x => (abs_of_nonneg ((hP i).nonneg o x)).le)
  have hy := hx.inverse h₀ h₁ (fun i o => initial hr ha i o (hm i o))
  refine (hy.mul h₀ (scaled hr ha hk hV hP hm hd hu)).mono h₀ fun i o => ?_
  let X₀ := ρ (scalar (Seed.source a) (P i o))
  have hz : PowerSeries.constantCoeff X₀ ≠ 0 := by
    unfold X₀
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,hr.initial ha,Survey.scalar_origin]
    exact (hm i o).ne'
  have he : (value v.q ρ (Seed.source a) (P i) (P i) o)⁻¹ *
      PowerSeries.C (mass (P i) v.q o)⁻¹ = X₀⁻¹ := by
    apply (PowerSeries.eq_inv_iff_mul_eq_one hz).mpr
    rw [mul_assoc]
    exact PowerSeries.inv_mul_cancel _ (by rw [initial hr ha i o (hm i o)]; exact one_ne_zero)
  rw [show ρ (scalar (Seed.source a) (P i o)) = X₀ from rfl,← he,mul_assoc,
    abs_of_nonneg (apply_nonneg ..)]
  exact (map_mul_le_mul _ _ _).trans (le_abs_self _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Stationary

/-! The finite stationary jet on a real arc is a linear combination
of the controlled law coefficients. Integration of any finite auxiliary
experiment commutes with the same coefficient functional. -/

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

theorem arc (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ j ≤ M, PowerSeries.coeff j (φ (complexSeries _ (a.drift i))) = 0)
    (k : ℕ) (hₖ : k ≤ M) :
    ∃ L ∈ space v.fixed, ∀ (S : Finset Site) (f : (↥S → A) → ℝ),
      PowerSeries.coeff k (ρ (scalar (Seed.source a) f)) = L (cylinder v.fixed f) := by
  obtain ⟨U,hU⟩ := Seed.coordinate hr ha hk k hₖ
  let b (d : Fin r →₀ ℕ) := U (∏ i, a.eval M (X i) ^ d i)
  refine ⟨∑ d ∈ Jet.box (Fin r) M, b d • term d s.dynamics.Q,
    Submodule.sum_mem _ fun d _ => (space _).smul_mem _ (coefficient s d),fun S f => ?_⟩
  rw [Seed.marginal a f (cylinder v.fixed f) (Meet.Terminal.evaluate_word v.q S f),
    ← hU,← Letter.Period.atRoot_apply a.centered,← StationaryCoordinates.eval,
    read_box (a.eval M) (a.eval_tail M),map_sum,LinearMap.sum_apply]
  refine sum_congr rfl fun d _ => ?_
  rw [← Algebra.smul_def,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,reading,value_embed]
  exact mul_comm _ _

variable {Ω : Type} [Fintype Ω] {S : Finset Site} (Y : Ω → (↥S → A) → ℝ)

def test (f : Ω → ℝ) (x : ↥S → A) := ∑ o, Y o x * f o

theorem sample (hr : Realizes ρ φ) (k : ℕ) (f : Ω → ℝ) :
    PowerSeries.coeff k (ρ (scalar (Seed.source a) (test Y f))) =
      ∑ o, PowerSeries.coeff k (ρ (scalar (Seed.source a) (Y o))) * f o := by
  have he : scalar (Seed.source a) (test Y f) =
      ∑ o, algebraMap ℝ _ (f o) * scalar (Seed.source a) (Y o) := by
    simp only [scalar,test,map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun o _ => sum_congr rfl fun x _ => by ac_rfl
  rw [he,map_sum,map_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [map_mul,hr.constant,PowerSeries.coeff_C_mul,mul_comm]

def mass (q : Letters A) (o : Ω) := ∑ x, entries q S x * Y o x

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem test_bound (hY : ∀ o x, 0 ≤ Y o x) (h₁ : ∀ x, ∑ o, Y o x = 1)
    (f : Ω → ℝ) (hf : ∀ x, |f x| ≤ 1) (x : ↥S → A) : |test Y f x| ≤ 1 := by
  refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum fun o _ => ?_) (h₁ x).le)
  rw [abs_mul,abs_of_nonneg (hY o x)]
  exact mul_le_of_le_one_right (hY o x) (hf o)

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem test_mean (q : Letters A) (hY : ∀ o x, 0 ≤ Y o x) (f : Ω → ℝ) :
    ∑ x, entries q S x * |test Y f x| ≤ ∑ o, mass Y q o * |f o| := by
  simp only [mass,sum_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun o x => entries q S x * Y o x * |f o|)]
  refine sum_le_sum fun x _ => ?_
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) measureReal_nonneg).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun o _ => by rw [abs_mul,abs_of_nonneg (hY o x),mul_assoc]; exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density
end

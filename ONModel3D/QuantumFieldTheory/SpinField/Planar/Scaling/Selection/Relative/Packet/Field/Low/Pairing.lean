module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Estimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At sufficiently large depth an actual exterior letter test is
paired with the fine cylinder on the normalized field. Express
this measurement using one common Euclidean radial scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Exterior

open Critical Stress MeasureTheory Reference Meet.Reading
open Stress.Insertion.Radial (flow UnitRadius flow_symm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (extent width_extent)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {w : space Q Δ} (e : Exterior v w)

def scale (k : ℕ) := e.R.val * (width m:ℝ)^k

def radius (n k : ℕ) := (Model.ball n).val / e.scale k

def state := Radial.outward v.system 0 e.R e.field

def gauge (d : ℝ) (k : ℕ) : Hilbert v.q →L[ℝ] ℝ :=
  e.scale k ^ d • (innerSL ℝ e.letter).comp ((Orbit.step v.fixed)^k)

theorem gauge_apply (d : ℝ) (k : ℕ) (F : Hilbert v.q) :
    e.gauge d k F = e.scale k ^ d * ⟪e.letter,(Orbit.step v.fixed ^ k) F⟫ := rfl

theorem state_sub : e.state - w ∈ (band Q Δ)ᗮ := e.residual

theorem scale_one (k : ℕ) : 1 ≤ e.scale k :=
  one_le_mul_of_one_le_of_one_le e.one (one_le_pow₀ (one_le_two.trans v.wide.le))

theorem scale_pos (k : ℕ) : 0 < e.scale k := zero_lt_one.trans_le (e.scale_one k)

theorem mul_radius (n k : ℕ) : (Model.ball n).val = e.scale k * e.radius n k :=
  (mul_div_cancel₀ _ (e.scale_pos k).ne').symm

variable {n k : ℕ}

theorem unit (hk : 4*((n:ℝ)+1) < (width m:ℝ)^k) :
    UnitRadius (e.radius n k) := by
  refine ⟨div_pos (Model.ball n).property (e.scale_pos k),(div_le_one (e.scale_pos k)).mpr ?_⟩
  have hs : (width m:ℝ)^k ≤ e.scale k := le_mul_of_one_le_left (by positivity) e.one
  change 2*((n:ℝ)+1) ≤ _
  linarith only [hk,hs,Nat.cast_nonneg (α := ℝ) n]

theorem magnify (n k : ℕ) :
    (Annulus.shrink (Model.ball n) (extent m k)).val = e.R.val * e.radius n (k+1) := by
  change (Model.ball n).val * (width (extent m k):ℝ)⁻¹ = e.R.val *
    ((Model.ball n).val / (e.R.val*(width m:ℝ)^(k+1)))
  rw [width_extent,Nat.cast_pow,div_eq_mul_inv,mul_inv_rev]
  have h₀ : 0 < e.R.val := e.R.property
  field_simp

theorem integral (f : (↥(box n) → A) → ℝ)
    (hk : 4*((n:ℝ)+1) < (width m:ℝ)^(k+1)) :
    (∫ ω, mean v.W n f (Sensor.D Δ (extent m k) ω) * value v.W e.T e.f ω
      ∂(normalizedLaw Q).toMeasure) =
    ⟪(v.cylinder f).read v.system,
      flow (magneticExtension (normalizedKernel Q)) Δ (e.radius n (k+1)) e.state⟫ := by
  have ht := e.unit hk
  let u : Spacing := ⟨e.radius n (k+1),ht.1⟩
  let r := extent m k
  have hs := Annulus.shrink_eq (Model.ball n) r
  let h := (v.cylinder f).scale Δ r hs
  have he := Radial.crossed v.system 0 (t := u) (e.magnify n k) ht.2 (h.vector v.system) e.field
  rw [← flow_symm v.system.geometry.conformal v.system.geometry.bounded ht]
  rw [← (v.cylinder f).read_scale v.system r hs]
  refine Eq.trans ?_ he
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.represents v.system,e.moment.coeFn_toLp] with ω hx hy
  change _ = ⟪(h.vector v.system).val ω,e.moment.toLp _ ω⟫
  simp only [Real.inner_apply,hx,hy,Function.comp_apply,r]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Exterior
end

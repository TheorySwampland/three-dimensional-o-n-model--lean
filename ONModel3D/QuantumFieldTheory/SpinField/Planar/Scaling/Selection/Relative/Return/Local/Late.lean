module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Hole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After the initial clearance, disjoint private draws and annular
propagation apply to the very same reverse letter operator. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local

open Critical Reference MeasureTheory Meet.Reading
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Packet Packet.Field
open Packet.Field.Annulus (Gap fraction High)
open Recovery.Layer.Band.Tree (extent width_extent)
open scoped RealInnerProductSpace ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ α : ℝ} {m p : ℕ} (v : Model Q Δ m A)

theorem late (hg : Gap v.system α) (hp : 2 ≤ p) :
    ∃ C ≥ (1:ℝ), ∀ n j t : ℕ, 16*((n:ℝ)+1) < (width m:ℝ)^(j+1) →
      ∀ f : (↥(box n) → A) → ℝ, High v.system (v.cylinder f) →
      let y := (Hilbert.tests v.q).expand (box n) f
      ∀ (T : Finset Site) (g : (↥T → A) → ℝ) (q : ℝ), (p:ℝ).HolderConjugate q →
      |⟪(Orbit.step v.fixed ^ (j+2+t)) y,(Hilbert.tests v.q).expand T g⟫| ≤
        C * (((fraction m).val^α)^t * lpNorm y p v.q.toMeasure) *
          lpNorm ((Hilbert.tests v.q).expand T g) (ENNReal.ofReal q) v.q.toMeasure := by
  let R : Spacing := ⟨1/4,by norm_num⟩
  obtain ⟨C,hC,h⟩ := high_pair v R hg hp
  refine ⟨C,hC,?_⟩
  intro n j t hj f hf y T g q hpq
  let b := (width m:ℝ)
  have hw : 1 ≤ b := one_le_two.trans v.wide.le
  have hn : (Model.ball n).val ≤ b^(j+2+t-1)/8 := by
    have hi := pow_le_pow_right₀ hw (show j+1 ≤ j+2+t-1 by omega)
    change 16*((n:ℝ)+1) < b^(j+1) at hj
    change 2*((n:ℝ)+1) ≤ _
    linarith only [hj,hi]
  have hk : (Model.ball n).val/(width (extent m j):ℝ) ≤ R.val := by
    rw [width_extent,Nat.cast_pow,div_le_iff₀ (by positivity)]
    change 2*((n:ℝ)+1) ≤ (1/4)*_
    linarith only [hj]
  obtain ⟨Z,hz,hB,hk',he⟩ := hole v (t := j+2+t) (by omega) hn f g
  have hscale : (width m:ℝ)^(j+2+t-1)/4 =
      (width (extent m j):ℝ) * ((width m:ℝ)^t * R.val) := by
    rw [show j+2+t-1 = j+1+t by omega,pow_add,width_extent,Nat.cast_pow]
    change _ = _ * (_ * (1/4))
    ring
  rw [hscale] at hz
  rw [he]
  refine (h n _ t f hf hk Z hz hB q hpq).trans ?_
  have hq : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hpq.symm.lt.le
  have hc := zero_le_one.trans hC
  exact mul_le_mul_of_nonneg_left (hk' _ hq ENNReal.ofReal_ne_top)
    (mul_nonneg hc (mul_nonneg (pow_nonneg (Real.rpow_nonneg (fraction m).property.le _) _)
      lpNorm_nonneg))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local
end

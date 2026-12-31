module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Leading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Ratio
import Mathlib.Tactic.Ring

/-! A central point has no positional motion. Its change of unit
is just multiplication by the scalar magnetic character. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {q : ℕ} {T : ℝ}

open Network.Flow (Family Item Plain join leaf)
open Network.Flow.Mark (Space Leg)
open Speed.Depth.Radial.Magnetic.Word

variable {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)
    (W : Fin 2 → Label s) (χ : ℝ → QuotientRing (Fin r) a.drift M) (c : J)

open Critical (Spacing)
open Network.Flow (Frame)
open Network.Flow.Mark (Exterior Center Dilates)
open Network.Flow.Slot (shrinkBy)

theorem center_value (h₁ : χ 1 = 1) (w : Family) (hw : Exterior w) (τ : Spacing) (i : Fin 2) :
    value a M φ W χ c (join w (leaf ((0,τ),i))) =
      φ (χ τ.val) * value a M φ W χ c (join w (leaf (Frame.unit,i))) := by
  have hs (t : Spacing) : Function.Injective (locations (join w (leaf ((0,t),i)))) := by
    rw [join_location]
    exact Fin.append_injective_iff.mpr ⟨hw.2.1,fun j k _ => Subsingleton.elim (α := Fin 1) j k,
      fun j _ => hw.2.2 j⟩
  have hu (t : Spacing) : units χ (leaf ((0,t),i)) = χ t.val :=
    Fin.prod_univ_one (fun _ => χ t.val)
  have he (t : Spacing) :
      value a M φ W χ c (join w (leaf ((0,t),i))) =
        c^(w.1+1) * φ (units χ w * χ t.val *
          direct a M (tags W w) (fun _ : Fin 1 => W i) (locations w) 0) := by
    rw [value,ite_eq_left (hs t),moment_join,hu]
    rfl
  change value _ _ _ _ _ _ _ = _ * value a M φ W χ c (join w (leaf ((0,Frame.unit.2),i)))
  rw [he,he,show Frame.unit.2.val = 1 from rfl,h₁,mul_one]
  simp only [map_mul]
  ring

theorem marked_center (h₁ : χ 1 = 1) (τ : Spacing) (t : J) (ht : t * φ (χ τ.val) = 1) :
    Center (functional a M φ W χ c) τ t := by
  intro w hw i
  rw [functional_word,functional_word,center_value a M φ W χ c h₁ w hw,
    ← mul_assoc,ht,one_mul]

theorem dilates (h₁ : χ 1 = 1) (d : Spacing) (t : J)
    (ht : ∀ n : ℕ, φ (χ ((d.val⁻¹)^n)) = t^n)
    (hc : ∀ n w, Plain w →
      value a M φ W χ c (shrinkBy (lens d n) w) = value a M φ W χ c w) :
    Dilates (Network.Flow.Mark.moment (functional a M φ W χ c)) d t := by
  constructor
  · intro n w hw
    rw [functional_word,functional_word,hc n w hw]
  intro n w hw i
  have he : shrinkBy (lens d n) (leaf (Frame.unit,i)) = leaf ((0,lens d n),i) := by
    refine Sigma.ext rfl (heq_of_eq (funext fun _ => ?_))
    refine congrArg Sum.inl (Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl))
    · exact smul_zero _
    exact mul_one _
  rw [he,functional_word,functional_word,center_value a M φ W χ c h₁ w hw,lens_val,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end

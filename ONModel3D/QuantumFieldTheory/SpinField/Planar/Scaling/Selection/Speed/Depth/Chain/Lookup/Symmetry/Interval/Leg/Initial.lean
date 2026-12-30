module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Wave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Readout
import Mathlib.Tactic.Ring

/-! The center of the scalar interval is a function of the
magnetic data alone. It is fixed before acquiring the auxiliary
alphabet and equals the coefficient of the actual tagged table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Reference MeasureTheory Critical
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Radial (System)
open Meet.Restart.Tagged (reader)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Recovery.Letter
open Recovery.Layer.Match
open UniqueCFT.Report (Law)

variable {Q μ : FieldLaw 2} {Δ : ℝ} {ψ : RealTest} (s : System Q Δ) (c : Spacing)

/-- The factor converting the original field into the normalized field
appears once in the sine frequency. -/
def start (ψ : RealTest) (e : Tag.Gain) (ξ : ℝ) :=
  let z := ξ * (c.val / gain Q)
  e.val * z * (amplitude s 0 (wave s ψ 0 z) + amplitude s 1 (wave s ψ 1 z)) / 2

theorem positive (hp : Pack.Probe μ ψ) (e : Tag.Gain) :
    ∃ b > (0:ℝ), ∀ ξ ∈ Set.Ioc (0:ℝ) b, 0 < start s c ψ e ξ := by
  obtain ⟨b,hb,h⟩ := wave_positive s hp c
  refine ⟨b,hb,fun ξ hξ => ?_⟩
  exact half_pos (mul_pos (mul_pos e.pos (mul_pos hξ.1 (div_pos c.property s.positive)))
    (add_pos (h ξ hξ 0) (h ξ hξ 1)))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {q r : ℕ}
    {A : Type} [Fintype A] [MeasurableSpace A] {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain} {ε d ξ : ℝ}

theorem initial_vector (h : Tag.Fits ν ε f R e d) (hξ : 0 < ξ) (i : Fin 2) :
    let z := ξ * (c.val / gain Q)
    vector Q (rebase Q c (reader h ψ ξ)) i = (e.val * z) • wave s ψ i z := by
  intro z
  have hz : 0 < z := mul_pos hξ (div_pos c.property s.positive)
  apply Lp.ext
  refine (vector_ae _ _ _).trans (Filter.EventuallyEq.symm ?_)
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [wave_ae s ψ i z] with ω hω
  rw [Pi.smul_apply,hω,marker,rebase_law,Meet.Restart.Tagged.mark]
  simp only [Observation.word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Observation.sine_eq hz.ne',smul_apply,smul_eq_mul]
  rw [mul_assoc e.val,div_eq_inv_mul,mul_inv_cancel_left₀ hz.ne',← mul_assoc ξ]

theorem initial_coefficient (h : Tag.Fits ν ε f R e d) (hξ : 0 < ξ) :
    coefficient s (rebase Q c (reader h ψ ξ)) = start s c ψ e ξ := by
  simp only [coefficient,entry,initial_vector s c h hξ,map_smul,smul_eq_mul,start]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end

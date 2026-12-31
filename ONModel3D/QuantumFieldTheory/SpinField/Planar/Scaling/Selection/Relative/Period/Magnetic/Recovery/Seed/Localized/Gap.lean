module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Symmetric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The error in the chosen local column lies strictly above three, even when measured with the larger spectrum needed for the separated product estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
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

open Selection.Return.Local.Response (Moves weigh lower)
open Selection.Return.Local.Pair (jetRead)
open Band (Spectrum)

variable (w : Neutral s) {n N : ℕ}
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)


open Letter.Period.Magnetic.Short (Cloud region origin snap)
open Product (joint)
open Smooth (Available Label batch sites kernel)
open Selection.Return.Local.Response (Settles)
open Letter.Packet.Field.Low (Outer)
local notation "b" => (width m : ℝ)
variable {a M} {q : ℕ} {V : Spectrum s 3} {x : Cloud q}
    {he : Outer v} {z : Level s he 3} (p : Projection z)

theorem gap (V₄ : Spectrum s 4) (V : Spectrum s 3) :
    ∃ γ : ℝ, 3 < γ ∧ γ ≤ 4 ∧ ∀ x, V.Above a M 4 x → V₄.Above a M γ x := by
  let E := insert 4 ((Band.levels v 4).filter fun e => 3 < e)
  have hE : E.Nonempty := ⟨4,mem_insert_self _ _⟩
  let γ := E.min' hE
  have hγ : γ ∈ E := E.min'_mem hE
  have h₃ : 3 < γ := by
    rcases mem_insert.mp hγ with h | h
    · rw [h]
      norm_num
    · exact (mem_filter.mp h).2
  refine ⟨γ,h₃,E.min'_le _ (mem_insert_self _ _),fun x hx e he i => ?_⟩
  by_cases hd : e ≤ 3
  · refine ((V.dual e).compatible (a.eval M) (a.eval_tail M) le_rfl hd
      V.outside V.inside (V₄.dual e) i x).trans (sum_eq_zero fun k _ => ?_)
    exact mul_eq_zero_of_right _ (hx e (by linarith) k)
  exact (not_lt_of_ge (E.min'_le _ (mem_insert_of_mem
      (mem_filter.mpr ⟨Band.level_mem i,lt_of_not_ge hd⟩))) he).elim

theorem chosen_above {H : Fin r → Test}
    (hH : Chosen a M V w N H) (V₄ : Spectrum s 4) (j : Fin r) :
    V₄.Above a M 3 (H j) := by
  intro e hd i
  obtain ⟨γ,hγ,_,hg⟩ := gap (a := a) (M := M) V₄ V
  have h := hg _ (hH.error j)
  have h₁ := Smooth.centered_above a M w V₄ j e hd i
  have h₂ := h e (by linarith) i
  rw [Band.Spectrum.entry,map_sub,map_sub,sub_eq_zero] at h₂
  exact h₂.trans h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end

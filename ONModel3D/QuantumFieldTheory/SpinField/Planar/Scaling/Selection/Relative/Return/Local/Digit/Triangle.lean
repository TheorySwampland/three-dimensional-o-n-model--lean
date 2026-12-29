module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Resonance
import Mathlib.Tactic.Linarith

/-! Positive powers of the translation parameter in the reading of
a level d factor through levels d-k. The action on that level is the
identity whenever the lower levels vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection

open Critical Reference Module MvPowerSeries Finset
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Inner Outer Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular)
open Meet.Restart.Layer (shiftMap shiftMap_zero block)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v} {z : Level s he d}
    (p : Projection z)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "Test" => Series (Fin r) (regular v.fixed)

def Below (he : Outer v) (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) (d : ℝ) (x : Test) : Prop :=
  ∀ e : ℝ, e ≤ d-1 → ∀ {z' : Level s he e} (q : Projection z') (j : EnergyIndex v e),
    a.eval M (q.row j x) = 0

theorem shift (hd : d ≤ 3) (hi : Inner v) (u : Site) {x : Test}
    (hl : Below (s := s) he a M d x) (i : EnergyIndex v d) :
    a.eval M (p.row i (linear (shiftMap v.fixed v.homogeneous u) x)) =
      a.eval M (p.row i x) := by
  obtain ⟨N,_,hp⟩ := p.polynomial a M hd hi u
  have hz (k : ℕ) (hk : k ∈ range N) (hk' : k ≠ 0) :
      a.eval M (p.power u N k i x) = 0 := by
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk'
    have he' : d-k ≤ d-1 := sub_le_sub_left hk₁ _
    have hd' : d-k ≤ 3 := by linarith
    obtain ⟨y,⟨q⟩⟩ := resolution s he hi _ hd'
    rw [q.factor a M hd' hi (p.power u N k) z.increment z.zero (hp.scale (mem_range.mp hk))]
    exact sum_eq_zero fun j _ => by rw [hl _ he' q j,mul_zero]
  have h0 : linear (shiftMap v.fixed v.homogeneous ((0:ℕ) • u)) x = x := by
    rw [zero_smul,shiftMap_zero]
    apply Series.ext
    intro e
    rfl
  have h1 := hp i x 1
  rw [one_smul] at h1
  have h' := hp i x 0
  rw [h0] at h'
  rw [h1,h']
  refine sum_congr rfl fun k hk => ?_
  by_cases hk' : k = 0
  · simp only [hk',pow_zero]
  rw [hz k hk hk',smul_zero,smul_zero]

theorem collect (hd : d ≤ 3) (hi : Inner v) {x : Test}
    (hl : Below (s := s) he a M d x) (i : EnergyIndex v d) :
    a.eval M (p.row i (linear (block v.fixed v.homogeneous) x)) =
      ((width m:ℝ)^3) • a.eval M (p.row i x) := by
  have hb : linear (block v.fixed v.homogeneous) x =
      ∑ u ∈ box m, linear (shiftMap v.fixed v.homogeneous u) x := by
    apply Series.ext
    intro e
    simp only [term_linear,block,LinearMap.sum_apply,map_sum]
  have hc : (box m).card = (width m)^3 := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card,width]
  rw [hb,map_sum,map_sum]
  simp only [p.shift a M hd hi _ hl,sum_const,hc,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection
end

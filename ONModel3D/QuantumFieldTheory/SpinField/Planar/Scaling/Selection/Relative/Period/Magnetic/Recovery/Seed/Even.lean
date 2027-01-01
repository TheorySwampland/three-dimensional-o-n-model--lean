module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Average

/-! The signed invariance of the chosen series holds coefficientwise for its actual word table by finite cylinder recovery. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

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

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
  (Group3 Signed site)
open Smooth (turn)
open Band (Spectrum)

variable {n N : ℕ} {w : Neutral s} {V : Spectrum s 3}

theorem fixed_word {x : Series (Fin r) (regular v.fixed)}
    {f : (↥(box N) → A) → MvPowerSeries (Fin r) ℝ}
    (hx : Invariant x) (hf : Written x f) (g : Group3) (z : ↥(box N) → A) :
    f (v.U.pattern g N z) = f z := by
  apply MvPowerSeries.ext
  intro d
  have ht : v.U.onTest v.fixed g (term d x) = term d x := by
    have hh := congrArg (term d) (hx g)
    rwa [turn,term_linear] at hh
  have he := Low.onTest v (hf d) g
  rw [ht,hf] at he
  have hh := congrArg ((Meet.Reading.Orbit.source v.fixed).average (box N) z) he
  rw [(Meet.Reading.Orbit.source v.fixed).average_expand (Finset.Subset.refl _),
    (Meet.Reading.Orbit.source v.fixed).average_expand (Finset.Subset.refl _)] at hh
  exact hh.symm

theorem combine_signed (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n) {G : Fin r → (↥(box N) → A) → R}
    (h : Seeded a M w V N G) (g : Signed (Fin 2)) (z : ↥(box N) → A) :
    combine a M ψ u G ((v.U.letter (1,g)).symm ∘ z) = combine a M ψ u G z := by
  obtain ⟨X,hX,hG⟩ := h.test
  have ht : (v.U.letter (1,g)).symm ∘ z = v.U.pattern (1,g) N z := by
    funext i
    refine congrArg (v.U.letter (1,g)).symm (congrArg z (Subtype.ext ?_))
    change i.val = v.U.site (1,g) i.val
    rw [v.sites,show ((1,g) : Group3).1 = 1 from rfl,map_one]
    rfl
  rw [ht,combine,combine]
  exact sum_congr rfl fun j _ => by rw [fixed_word (hX.fixed j) (hG j)]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end

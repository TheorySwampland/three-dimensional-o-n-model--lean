module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Bayes
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Neutral

/-! Formal cylinder tables move by the actual shifted coordinates and can be read on any larger support. -/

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

open Letter.Packet (Localized)
open Meet.Reading (Hilbert project Tests)
open Meet.Restart.Layer (translate_expand shiftMap_apply)
open StatisticalMechanics (moveIndex)

variable {X D : Finset Site}

def Written (x : Test) (g : (↥X → A) → R) : Prop :=
  ∀ d, (term d x).val = (Hilbert.tests v.q).expand X (fun y => coeff d (g y))

theorem table {x : Series (Fin r) (regular v.fixed)} {N : ℕ}
    (h : ∀ d, Localized N (term d x)) : ∃ g : (↥(box N) → A) → R, Written x g := by
  choose f hf using fun d => v.representative _ (h d)
  exact ⟨fun y d => f d y,hf⟩

variable {x : Series (Fin r) (regular v.fixed)}
    {g : (↥X → A) → MvPowerSeries (Fin r) ℝ}

theorem Written.shift (hx : Written x g) (u : Site) :
    Written (linear (S u) x) (X := StatisticalMechanics.move u X)
      (fun y => g (y ∘ moveIndex u X)) := by
  intro d
  rw [term_linear,shiftMap_apply,hx d,translate_expand]

theorem Written.larger (hx : Written x g) (h : X ⊆ D) :
    Written x (X := D) (fun y => g (Meet.Reading.project h y)) := by
  intro d
  rw [hx d,(Hilbert.tests v.q).expand_refine h]
  rfl

theorem Written.expand (hx : Written x g) :
    x = ∑ y, g y • embed (event v ⟨X,y⟩) := by
  apply Series.ext
  intro d
  apply Subtype.ext
  rw [hx d,map_sum,Submodule.coe_sum,Tests.expand]
  refine sum_congr rfl fun y _ => ?_
  rw [Neutral.term_scalar_unit,Submodule.coe_smul_of_tower,event,unitTest,
    LocalTest.label_one v.estimates]

theorem event_nested (t : Letter.Pattern A) (h : t.1 ⊆ X) (y : ↥X → A) :
    linear ((LocalTest.label (hk := v.fixed)).mark t.1 t.2)
      (embed (event v ⟨X,y⟩) : Test) =
      if Meet.Reading.project h y = t.2 then embed (event v ⟨X,y⟩) else 0 := by
  rw [linear_embed]
  unfold event
  rw [LocalTest.label.nested h]
  split
  · rfl
  apply Series.ext
  intro d
  rw [term_embed,map_zero]
  split <;> rfl

def sumOn {E : Type} [CommRing E] (q : Letter.Pattern A → E)
    (f : (↥X → A) → E) (t : Letter.Pattern A) (h : t.1 ⊆ X) :=
  ∑ y : ↥X → A with Meet.Reading.project h y = t.2, f y * q ⟨X,y⟩

theorem observed (hx : Written x g) (t : Letter.Pattern A) (h : t.1 ⊆ X) :
    observe a M t x = sumOn (a.eval M ∘ Letter.Center.Test.words v.estimates s.dynamics.Q)
      (a.eval M ∘ g) t h := by
  rw [observe,hx.expand,map_sum,map_sum,map_sum,sumOn,sum_filter]
  refine sum_congr rfl fun y _ => ?_
  rw [map_smul,event_nested t h]
  split
  · rw [map_smul,smul_eq_mul,map_mul]
    rfl
  rw [map_smul,map_zero,smul_eq_mul,mul_zero,map_zero]

theorem sampled {E : Type} [CommRing E] [Algebra ℝ E] (φ : B →ₐ[ℝ] E)
    {q : Letter.Pattern A → E}
    (hl : ∀ t, φ (a.eval M (Letter.Center.Test.words v.estimates s.dynamics.Q t)) = q t)
    (hx : Written x g) (t : Letter.Pattern A) (h : t.1 ⊆ X) :
    φ (observe a M t x) = sumOn q (φ ∘ a.eval M ∘ g) t h := by
  rw [observed a M hx t h,sumOn,map_sum,sumOn]
  exact sum_congr rfl fun i _ => by rw [map_mul,Function.comp_apply,Function.comp_apply,hl]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end

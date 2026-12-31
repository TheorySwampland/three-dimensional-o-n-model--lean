module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Sensor

/-! Three unnormalized comparisons suffice for raw recovery.
Only the probabilities of the complete record, a marked local
record, and an independent two-sign product are compared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset WordJet PowerSeries
open Reference (Letters)
open Meet.Mixing (mean)
open scoped Classical

namespace Panel
variable {A X σ Y : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype Y]
    {T : Panel A} {i : T.I}
    (U : ℤ → Reference.Expansion σ A X) (s : σ) (n : ℤ)
    (p : Letters A) (x : X)

local notation "G" => Profile.test U s n
local notation "P" => mean p (sites T)

variable (L : Lens T i Y)
    (hq : T.Positive (base ∘ Profile.test U s n)) (hu : T.Positive (mean p T.sites))
local notation "W" => T.ordinary G P (test_graded U s n) hq hu

variable {m : ℕ} {K ε : ℝ}

def difference {S : Finset Site} (m : ℕ) (f : (↥S → A) → ℝ) :=
  |mean p S f - WordJet.read m (G f x)|

theorem Lens.realize (hb : ∀ j, |(base (G (T.pair i)))⁻¹ * L.product j| ≤ K)
    (hm : ∀ j, |(Real.sqrt (base (G (T.pair i))))⁻¹ * L.mark j| ≤ K)
    (he : (∑ y, ∑ j, difference U s n p x m (L.joint y j)) +
      ∑ j, difference U s n p x m (L.pair j) ≤ ε) :
    ∃ v : WordJet.Sensor ((W).table x) i, v.Bounded K ∧ v.variation m ≤ ε :=
  ⟨L.sensor U s n p x hq hu,⟨fun j _ => hb j,fun _ _ j _ => hm j⟩,he⟩

theorem raw (h : ∑ o ∈ T.atoms, difference U s n p x m (T.joint o) ≤ ε)
    (hL : ∀ i ∈ T.legs, ∃ (Y : Type) (_hY : Fintype Y) (L : Lens T i Y),
      (∀ j, |(base (G (T.pair i)))⁻¹ * L.product j| ≤ K) ∧
      (∀ j, |(Real.sqrt (base (G (T.pair i))))⁻¹ * L.mark j| ≤ K) ∧
      (∑ y, ∑ j, difference U s n p x m (L.joint y j)) +
        ∑ j, difference U s n p x m (L.pair j) ≤ ε) :
    ((W).table x).Raw m K ε := by
  constructor
  · refine le_trans (le_of_eq (sum_congr rfl fun o ho => ?_)) h
    have hp := (hq.joint o ho).ne'
    dsimp only [Function.comp_apply] at hp
    change |P (T.joint o) - base (G (T.joint o)) *
      WordJet.read m (unitSeries (G (T.joint o)) x)| = _
    rw [unitSeries,ite_eq_right hp,WordJet.read_weight,mul_inv_cancel_left₀ hp]
    rfl
  intro j hj
  obtain ⟨Y,hY,L,hb,hm,he⟩ := hL j hj
  exact L.realize U s n p x hq hu hb hm he

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end

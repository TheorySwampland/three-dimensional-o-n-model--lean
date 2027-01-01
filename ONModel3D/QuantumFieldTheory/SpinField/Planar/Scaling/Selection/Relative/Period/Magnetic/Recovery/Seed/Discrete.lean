module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Flight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Limit

/-! The mixed fine observable is the product of the private likelihood and the insertion evaluated on the same assignment. -/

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

open Selection.Return.Local.Response (lower)
open Selection.Return.Local.Pair (jetRead)
open Band (Spectrum)

variable {n N : ℕ} {w : Neutral s} {V : Spectrum s 3}
    {Θ : Type} [Fintype Θ] {c l : ℝ} {f : Report.Fourier m A Θ Δ c} {mark : Fin 2 → A → ℝ}

theorem flight (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n) {G : Fin r → (↥(box N) → A) → R}
    (h : Seeded a M w V N G) (hf : f.Realizes v.K mark l)
    {law : Letter.Pattern A → Jet ℂ n}
    (hl : ∀ t, jetRead a M (lower a M ψ)
      (a.eval M (Letter.Center.Test.words v.estimates s.dynamics.Q t)) = law t) :
    Flight v.K l (combine a M ψ u G) law := by
  obtain ⟨T,_,hT⟩ := h.test
  intro d w i
  let X := layer m l d w (box N) i
  have h₁ : forest m l d w.1 ⊆ X := subset_union_left
  have h₂ : StatisticalMechanics.move i (box N) ⊆ X := subset_union_right
  rw [show combine a M ψ u G = fun z => ∑ j, u j * jetRead a M (lower a M ψ)
    (a.eval M (G j z)) from rfl,measure_mix a M _ hl T G hT]
  simp_rw [fun j => on_fine a M hf _ hl (hT j) i d w h₁ h₂,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  have he : (fun y : ↥(box N) => extend z (i+y.val)) =
      Meet.Reading.project h₂ z ∘ StatisticalMechanics.moveIndex i (box N) :=
    congrArg (· ∘ StatisticalMechanics.moveIndex i (box N)) (extend_restrict h₂ z)
  simp only [tagged,translated,he,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def]
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end

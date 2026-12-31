module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Read

/-! One symmetric finite family suffices for every pattern and every scalar functional on the lower jet. -/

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

open Selection.Return.Local.Response (Moves weigh lower)
open Selection.Return.Local.Pair (jetRead)
open Band (Spectrum)

variable (w : Neutral s) {n N : ℕ}
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)

def combine (g : Fin r → (↥(box N) → A) → R) (z : ↥(box N) → A) : Jet ℂ n :=
  ∑ i, u i * jetRead a M (lower a M ψ) (a.eval M (g i z))

variable {q : Letter.Pattern A → Jet ℂ n}
    (hl : ∀ t, jetRead a M (lower a M ψ)
      (a.eval M (Letter.Center.Test.words v.estimates s.dynamics.Q t)) = q t)

include hl in
theorem digits_eq (H : Fin r → Test) (g : Fin r → (↥(box N) → A) → R)
    (hx : ∀ i, Written (H i) (g i)) (L : Dual ℝ (Jet ℂ n))
    (t : Letter.Pattern A) (y : Site) (d : ℕ) :
    L (digits v.K q (combine a M ψ u g) t y d) =
      coarse a M (fun i => weigh a M (lower a M ψ) L (u i)) H t y d := by
  rw [coarse_fine,digits,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show combine a M ψ u g = fun z => ∑ j, u j * jetRead a M (lower a M ψ)
    (a.eval M (g j z)) from rfl,measure_mix a M _ hl H g hx,map_sum]
  rfl

structure Seeded (V : Spectrum s 3) (N : ℕ)
    (g : Fin r → (↥(box N) → A) → MvPowerSeries (Fin r) ℝ) : Prop where
  test : ∃ H, Chosen a M V w N H ∧ ∀ i, Written (H i) (g i)

theorem exists_seeded (V : Spectrum s 3) : ∃ N g, Seeded a M w V N g := by
  obtain ⟨N,H,hH⟩ := choose a M V w
  choose g hg using fun j => table (hH.supported j)
  exact ⟨N,g,⟨H,hH,hg⟩⟩

include hl in
theorem limit (hu : Moves a M w ψ u) {V : Spectrum s 3}
    {g : Fin r → (↥(box N) → A) → R} (hs : Seeded a M w V N g)
    (L : Dual ℝ (Jet ℂ n)) (t : Letter.Pattern A) (y : Site) :
    Tendsto (fun d => L (digits v.K q (combine a M ψ u g) t y d)) atTop
      (𝓝 (contribution a M w ψ u L t y)) := by
  obtain ⟨H,hH,hg⟩ := hs.test
  simp_rw [digits_eq a M ψ u hl H g hg L t y]
  exact weighted a M w hu hH L t y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Costs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Applied
import Mathlib.Tactic.Linarith

/-! Choose the initial screen, the infinite family of later screens and the admissible activity radius once, before taking any of the physical samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open MeasureTheory Filter Reference StatisticalMechanics NonGaussian Carrier
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open History (Stage Disclosure)
open Passage.Cover (Canonical)
open scoped Classical Topology
variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m N L : ℕ} {κ η χ c fee C : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U} {s : List (Stage (Word A m × U))}
    {t : Balance.Track A r J b G} {P : Seed.Single.Pair ν m s.length η χ c}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

structure Funding (hν : IsFreeBoundaryState betaChi ν)
    (t : Balance.Track A r J b G) (s : List (Stage (Word A m × U)))
    (P : Seed.Single.Pair ν m s.length η χ c) (hc : Meet.Mixing.Interior K)
    (L : ℕ) (κ C fee : ℝ) where
  rates : Rates
  start : ℕ
  ceiling : ℝ
  speed : ℝ
  alpha : ℝ
  floor : ℝ
  screen : Seed.Single.Screen (s := s) P hν t κ start ceiling speed
  uniform : Profile.Uniform ν m L κ C start 0 ceiling speed rates.seed
  cap : Capacity hc fee alpha rates.H
  large : rates.depth = P.menu.minimum
  rate : rates.d = P.menu.speed
  cost : rates.E = P.menu.multiplier
  positive : 0 < floor
  small : floor ≤ 1
  paid : ∀ w y, floor ≤ (rule hc 0 w).mass y/2
  allowance : fee * alpha ≤ P.menu.allowance * floor

theorem funding (hν : IsFreeBoundaryState betaChi ν) (hs : Steady ν m L)
    (hL : 1 ≤ L) (hκ : 0 < κ) (hu : κ ≤ 1)
    (t : Balance.Track A r J b G) (P : Seed.Single.Pair ν m s.length η χ c)
    (hd : Disclosure (b ∘ Prod.snd) s) (hf : Canonical A r J s)
    (hc : Meet.Mixing.Interior K) (C fee : ℝ)
    {M l : ℕ} {R D F : ℝ} (hM : 1025 ≤ M) (hR : 0 < R) (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ∃ f : Funding hν t s P hc L κ C fee, f.rates.M = M ∧ f.rates.L = l ∧
        f.rates.η ≤ R ∧ f.rates.C = D ∧ f.rates.F = F+1 := by
  obtain ⟨n,hn,H,hH,d,hd',h₀⟩ := Seed.Single.uniform_screen hν t P hd hf κ
  obtain ⟨a,δ,h₁,ha,hm,h₂,h₃,h₄,h₅⟩ := Rates.choose hc hν hs hL hκ hu C hn 0 hH.le hd'
    hM P.menu.lower P.menu.speed_pos P.menu.multiplier_pos fee l hR hD hF
  obtain ⟨v,hv,hb,α,_,_,hcap,hpay⟩ := ha.allowance P.menu.allowance_pos
  have hle : v ≤ 1 := by
    let i := Classical.arbitrary A
    let w : Word A m := fun _ => i
    exact (hb w i).trans (by linarith only [(rule hc 0 w).le_one i])
  exact ⟨⟨a,n,H,d,α,v,h₀,h₁,hcap,h₂,h₃,h₄,hv,hle,hb,hpay⟩,hm,h₅⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end

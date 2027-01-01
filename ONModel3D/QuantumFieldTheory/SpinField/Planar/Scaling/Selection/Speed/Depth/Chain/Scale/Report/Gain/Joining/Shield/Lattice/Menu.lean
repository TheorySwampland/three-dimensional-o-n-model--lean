module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Radius
import Mathlib.Tactic.Positivity

/-! Choose one exponential error and one jump before the annulus,
volume or calibration is specified. Only the final reserve depends
on the price count and the radius of the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset MeasureTheory StatisticalMechanics NonGaussian Filter
open Growth.Private (Volume)
open Frontier.Letter.Physical (Screening loss loss_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Raw (Probe)
open Real (exp)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m n : ℕ} {η χ c : ℝ}

def Grant (ν : ProbabilityMeasure (SpinConfiguration 2))
    (r₀ : ℕ) (D χ ε q l r : ℝ) (M W V N : ℕ) :=
  ∀ {B U T Y : Type} [Fintype B] [Fintype U] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {m d : ℕ}
    (A : Volume ν B U m)
    [MeasurableSpace.CountableOrCountablyGenerated
      (Pattern 2 A.region × A.State) (Pattern 2 A.region × A.State)]
    {L : Frontier.Layout T} {P : T → Probe A.region A.State} {θ : ℝ}
    {f : T → A.State → Y} (C : T → Finset (Finset T)),
    A.left = l → A.right = r → L.pivot = M → L.width = W → N ≤ L.last →
    (∀ I : Finset T, (I.filter fun i => L.level i < L.pivot).card ≤ V) →
    Screening A L P f r₀ d θ D χ ε →
    Frontier.Reserve L A.weight.law A.base.law q (r/l) V ∧
    Frontier.Deep (Raw.survey P θ C) L A.weight.law A.base.law ε q ∧
    Frontier.Sparse (Raw.survey P θ C) L A.weight.law A.base.law ε q

structure Menu (ν : ProbabilityMeasure (SpinConfiguration 2)) (m n : ℕ) (η χ c : ℝ) where
  R : ℕ
  d : ℕ
  m₀ : ℕ
  r₀ : ℕ
  s : ℝ
  α : ℝ
  b : ℝ
  positive : 0 < m
  large : 100 ≤ R
  ample : r₀ ≤ R
  rate : 0 < b
  leakage : χ ∈ Set.Ioc (0:ℝ) 1
  cost : 0 < c
  read : Charge ν η R (theta R) (exp (-(b*R)))
  step : Choice R (ranks n R) m₀ α s b
  jump : Jump m R (ranks n R) m₀ d
  polynomial : (width m:ℝ)^d ≤ powerCost m n * (R:ℝ)^325
  grant : ∀ {l r : ℝ}, 0 < l → 0 < r → ∀ M W V : ℕ, ∃ N,
    Grant ν r₀ (loss c) χ (exp (-(b*R))) (gain R s) l r M W V N

theorem menu (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η₀ > (0:ℝ), ∀ {η : ℝ}, η ≤ η₀ → ∀ m n : ℕ, 0 < m →
    ∀ {χ c : ℝ}, χ ∈ Set.Ioc (0:ℝ) 1 → 0 < c →
      ∀ N : ℕ, ∃ a : Menu ν m n η χ c, N ≤ a.R := by
  obtain ⟨η₀,b,hη,hb,ha⟩ := charge hν
  obtain ⟨r₀,s,hs,hu⟩ := Frontier.Letter.Physical.uniform hν
  refine ⟨η₀,hη,?_⟩
  intro η he m n hm χ c hx hc N
  obtain ⟨α,_,hr⟩ := choose m n hm hs.1 hs.2.le b
  have ht : Tendsto (fun t : ℕ => (2:ℕ)^t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hg := hu hb hx.1 hx.2 (loss_nonneg hc.le)
  obtain ⟨i,⟨hc',d,hd,hp⟩,h₁,h₂,h₃,h₄,h₅⟩ :=
    (hr.and ((ht.eventually ha).and ((ht.eventually hg).and
      ((ht.eventually (eventually_ge_atTop 100)).and
        ((ht.eventually (eventually_ge_atTop r₀)).and
          (ht.eventually (eventually_ge_atTop N))))))).exists
  exact ⟨⟨_,d,_,r₀,s,α,b,hm,h₃,h₄,hb,hx,hc,(h₁ η he).some,hc',hd,hp,h₂⟩,h₅⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Linear

/-! Fixed physical reporting distance. A common choice of the
magnetic unit passes every translated marked table and all moving
weights to the continuum pairing with the two external legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)
open Fixed StatisticalMechanics.PhaseDiagram

namespace Limit

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {c : ℝ} {m : ℕ → ℕ}

theorem Unit.weightedPairing (hc : Unit ν z Δ c m) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ N J K Δ) :
    WeightedPairing ν z μ Δ c m := by
  intro W H k hk hl M hM a t u v x A B hv hw
  let T := Sensor.table (window W c) H k hk M Δ a x t
  let D (j : ℕ) := Grid.Net.table W ν H k (m j) M t
  obtain ⟨p,q,hp,hq,hj⟩ :=
    (recording W H k hk a t u hν hS h.convergence hc hl hM hv).exists_laws
  obtain ⟨d,E,hd,hE,_,he⟩ := hp.bounded
  rw [← ordinary_eq hq]
  refine (hp.pairing_tendsto T.layout M hw).congr' ?_
  filter_upwards [hj,he] with j hj' he'
  exact (pairing_layout (p j) T.layout (D j) rfl rfl M (A j)).trans
    (discrete_eq hν hj' hd hE he' M (A j))

theorem WeightedPairing.pairing (h : WeightedPairing ν z μ Δ c m) :
    Pairing ν z μ Δ c m := by
  intro W H k hk hl M hM a t u v x A B hv ha
  let T := Sensor.table (window W c) H k hk M Δ a x t
  let w (Z : Tensor) := Response.Root.affine Z T.layout
  refine h W H k hk hl M hM a t u v x (w ∘ A) (w B) hv ?_
  intro n _ _ i b
  have hh := (Chain.strainMap n (T.pos ∘ i) b).continuous_of_finiteDimensional
  exact (hh.tendsto _).comp ha

theorem Unit.pairing (hc : Unit ν z Δ c m) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ N J K Δ) :
    Pairing ν z μ Δ c m :=
  (hc.weightedPairing hν hS h).pairing

theorem exists_pairing (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) :
    ∃ (c : ℝ) (m : ℕ → ℕ), Unit ν z Δ c m ∧ WeightedPairing ν z μ Δ c m ∧
      Pairing ν z μ Δ c m := by
  obtain ⟨c,m,hc⟩ := exists_unit hν hS h
  have hw := hc.weightedPairing hν hS h
  exact ⟨c,m,hc,hw,hw.pairing⟩

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end

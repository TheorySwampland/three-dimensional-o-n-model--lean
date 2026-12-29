module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Sparse

/-! Averaged posterior separation in the finite free annulus.
The reserve is charged only on the belt of accessible tiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match

open Filter MeasureTheory NonGaussian StatisticalMechanics PhaseDiagram
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology InnerProductSpace

open Root
open Stress.Fixed.Gap.Report (holeWeight holeWeight_pos holeWeight_support Test)
open Posterior
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)

local notation "Config" => SpinConfiguration 2

open Height.Distance (Profile)

variable {I : Type} [Fintype I] {L n s : ℕ}
    {N : Nets} {W : Grid.Window} {ν : Grid.Law} {r : ℕ}
    {ω : Nets.Sample} {b : Bool} {j : I → Nets.Label}
    {A : Site → Finset I} {S : Height.Distance.Profile → I × Fin 2 → Observable}

variable (d : Block.Display N W ν r ω b j 0 L n (bad n) A S)
    {ε C ξ : ℝ}

private def price (w : Point 2) (v : Site) (p : Block.Draw Height.Table I) : ℝ :=
  visible d (Height.level N.k N.D (w,p.2.1)) p.2.2 v p.1

include d in
private theorem measurable_price (w : Point 2) (v : Site) :
    Measurable (price d w v) := by
  unfold price
  by_cases hv : v ∈ good n
  · simp only [visible,ite_eq_left hv]
    exact d.measurable_rate w v
  · simp only [visible,ite_eq_right hv]
    exact measurable_const

include d in
private theorem prices (h : Belt L n s) (w : Point 2)
    (hε : 0 < ε) (hc : SparseControl ν ε ξ) (hD : 0 < N.D)
    (hl : N.length b * N.D ≤ Block.width L)
    (he : ∀ v ∈ good n, ∀ J ∈ Block.pinsets v,
      Block.smallAt N W ν r ω b j (A v) 0 L v w J ≤ ξ) :
    let μ := (XY.freeLaw betaChi (annulus 256 s)).toMeasure.prod (Height.uniform.prod (Grid.noise I))
    let f := fun η => Height.level N.k N.D (w,η)
    Probe.Samples (μ.map (Block.reported (S ∘ f))) (price d w) ε := by
  intro μ f
  refine ⟨measurable_price d w,?_,?_⟩
  · intro v p
    by_cases hv : v ∈ good n
    · unfold price visible
      rw [ite_eq_left hv]
      let a := d.rate (f p.2.1) p.2.2
      exact ⟨a.positive v p.1,(le_abs_self _).trans ((a.managed v).2 p.1)⟩
    · simp [price,visible,hv]
  · intro D hpair
    by_cases hu : D ⊆ good n
    · have hh : Measurable (Height.level N.k N.D) := Measurable.of_eval (Height.measurable_level _ _)
      have hf : Measurable f := hh.comp measurable_prodMk_left
      have hr : Measurable (Block.reported (S ∘ f)) := Block.measurable_reported
        (fun i => (d.measurable i).comp ((hf.comp measurable_fst).prodMk measurable_snd))
      have hp : Measurable (fun p => ∏ v ∈ D, price d w v p) :=
        Finset.measurable_fun_prod _ fun v _ => measurable_price d w v
      rw [integral_map_of_stronglyMeasurable hr hp.stronglyMeasurable]
      refine le_trans (le_of_eq (integral_congr_ae (.of_forall ?_)))
        (hc N W r ω b w j A 0 L D (annulus 256 s) hpair
          (fun v hv => h.reference v (hu hv)) hD hl
          (fun v hv => d.coverage v (Finset.mem_sdiff.mp (hu hv)).1
            (Finset.mem_sdiff.mp (hu hv)).2) (fun v hv => he v (hu hv)))
      intro p
      refine Finset.prod_congr rfl fun v hv => ?_
      have hvg := hu hv
      simp only [price,visible,ite_eq_left hvg]
      exact d.rate_eq (Finset.mem_sdiff.mp hvg).1 (Finset.mem_sdiff.mp hvg).2 w p
    · obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp hu
      have hz (p) : (∏ u ∈ D, price d w u p) = 0 :=
        Finset.prod_eq_zero hv (by simp [price,visible,hv'])
      simp only [hz,integral_zero]
      exact pow_nonneg hε.le _

include d in
set_option maxHeartbeats 800000 in
theorem average (h : Belt L n s) (w : Point 2) (hε : 0 < ε)
    (hun : Probe.Uniform ε C) (hc : SparseControl ν ε ξ) (hD : 0 < N.D)
    (hl : N.length b * N.D ≤ Block.width L)
    (he : ∀ v ∈ good n, ∀ J ∈ Block.pinsets v,
      Block.smallAt N W ν r ω b j (A v) 0 L v w J ≤ ξ)
    (hs : ∀ x i, DependsOn (S x i) (annulus 256 s : Set Site)) :
    (∫ η, Height.Endpoint.tv (XY.freeLaw betaChi (annulus 256 s))
      (S (Height.level N.k N.D (w,η))) (shell s) (shell (256*s)) ∂Height.uniform) ≤
      Block.averagePrice C 0 n := by
  let ρ := XY.freeLaw betaChi (annulus 256 s)
  let μ := ρ.toMeasure.prod (Height.uniform.prod (Grid.noise I))
  let f := fun η => Height.level N.k N.D (w,η)
  have hh : Measurable (Height.level N.k N.D) := Measurable.of_eval (Height.measurable_level _ _)
  have hf : Measurable f := hh.comp measurable_prodMk_left
  have hm (i) : Measurable fun p : Height.Table × Config => (S ∘ f) p.1 i p.2 :=
    (d.measurable i).comp ((hf.comp measurable_fst).prodMk measurable_snd)
  have hr := Block.measurable_reported (S := S ∘ f) hm
  have : IsProbabilityMeasure (μ.map (Block.reported (S ∘ f))) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  obtain ⟨F,hF⟩ := hun (prices d h w hε hc hD hl he) (Block.shell n) n
  obtain ⟨D,hd⟩ := hF.bounded
  have hp (η : Height.Table) (y : I × Fin 2 → ℝ) : Test (fun σ => F (σ,η,y)) D :=
    hd.comp (measurable_id.prodMk (measurable_const (a := (η,y))))
  have hv := Height.Variation.tv_average ρ Height.uniform (S := S ∘ f) hm hd
    (A := shell s) (B := shell (256*s)) (a := 2 * Real.exp (-(Probe.decay * n)))
    (b := (Block.shell n).card * Real.exp Probe.charge)
    (fun η y => gap_fixed d h (f η) y (hs _) (hp η y) (fun σ => hF.nonneg (σ,η,y))
      (fun o ho T ht ha σ => hF.pays o ho T ht ha (σ,η,y)))
  have hμ := hF.mean
  rw [integral_map_of_stronglyMeasurable hr hd.1.stronglyMeasurable] at hμ
  simp only [Block.averagePrice,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul]
  exact hv.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hμ zero_le_two)) (mul_nonneg zero_le_two (Real.exp_pos _).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match
end

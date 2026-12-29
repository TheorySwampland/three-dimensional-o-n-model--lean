module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Geometry.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Rate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Linarith

/-! One Gaussian report design works for every sufficiently large
double-cut annulus at a chosen accuracy. The design is fixed before
taking the lattice limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match

open Filter MeasureTheory NonGaussian StatisticalMechanics PhaseDiagram
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology InnerProductSpace

open Root

variable {I : Type} [Fintype I] {L n s : ℕ}
    {N : Nets} {W : Grid.Window} {ν : Grid.Law} {r : ℕ}
    {ω : Nets.Sample} {b : Bool} {j : I → Nets.Label}
    {A : Site → Finset I} {S : Height.Distance.Profile → I × Fin 2 → Observable}

private theorem pick (d : Block.Display N W ν r ω b j 0 L n (bad n) A S)
    {ε C ξ : ℝ} (h : Belt L n s) (hε : 0 < ε)
    (hun : Probe.Uniform ε C) (hc : SparseControl ν ε ξ) (hD : 0 < N.D)
    (hl : N.length b * N.D ≤ Block.width L)
    (he : ∀ v ∈ good n, ∀ J ∈ Block.pinsets v,
      Block.smallAt N W ν r ω b j (A v) 0 L v 0 J ≤ ξ)
    (hs : ∀ x i, DependsOn (S x i) (annulus 256 s : Set Site)) :
    ∃ θ : Height.Table, Height.Endpoint.tv (XY.freeLaw betaChi (annulus 256 s))
      (S (Height.level N.k N.D (0,θ))) (shell s) (shell (256*s)) ≤ Block.averagePrice C 0 n := by
  let f (θ : Height.Table) := Height.level N.k N.D (0,θ)
  have hh : Measurable (Height.level N.k N.D) := Measurable.of_eval (Height.measurable_level _ _)
  have hf : Measurable f := hh.comp measurable_prodMk_left
  have hm (i) : Measurable fun p : Height.Table × SpinConfiguration 2 => (S ∘ f) p.1 i p.2 :=
    (d.measurable i).comp ((hf.comp measurable_fst).prodMk measurable_snd)
  have ht := Height.Variation.tv_test (XY.freeLaw betaChi (annulus 256 s))
    (S := S ∘ f) hm (shell s) (shell (256*s))
  obtain ⟨θ,hθ⟩ := exists_le_integral (ht.integrable Height.uniform)
  exact ⟨θ,hθ.trans (average d h 0 hε hun hc hD hl he hs)⟩

set_option maxHeartbeats 1100000 in
theorem trial (hν : IsFreeBoundaryState betaChi ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p : ℕ) (d : Design p), ∀ᶠ s : ℕ in atTop, ∃ u : Fin p → ℝ,
      (∀ i, u i ∈ Set.Icc 1 2) ∧
      ∃ π : ProbabilityMeasure (Pattern 2 (annulus 256 s)), IsAnnulusLaw 256 s π ∧
        matchingError 256 s π Noise.gaussian (d.coeff ν s u) ≤ δ := by
  obtain ⟨ε,C,hε,hC,hun⟩ := Probe.uniform
  obtain ⟨ξ,hξ,hsp⟩ := sparseControl hν Current.bounded_twist hε
  obtain ⟨k,hk,D,m,hD,hDm,hm,hlocal⟩ := parameters hν hξ
  obtain ⟨M,hM,hs⟩ := rate hC hδ hm
  let W := Grid.Window.standard k hk
  refine ⟨size M k,design W hM hk,?_⟩
  have hℓ : Tendsto (fun s : ℕ => (s:ℝ)/M) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (zero_lt_one.trans_le hM)
  filter_upwards [hs,hℓ.eventually hlocal,hℓ.eventually_ge_atTop (4*k)]
    with s hsc hloc hwide
  let ℓ := (s:ℝ)/M
  let L := ⌊m*ℓ⌋₊
  let N := net hk D hwide
  let n := Block.count L s
  obtain ⟨hwidth,hscale,hprice⟩ := hsc
  obtain ⟨A,hd⟩ := display hM hk D hwide W ν hwidth hscale
  have hcell : (0 : Point 2) ∈ cell := by
    rw [mem_cell]
    intro i
    norm_num
  have he (v) (hv : v ∈ good n) (J) (hJ : J ∈ Block.pinsets v) :
      Block.smallAt N W ν (2*256*s) phase false (label M k) (A v) 0 L v 0 J ≤ ξ := by
    obtain ⟨hi,hb⟩ := Finset.mem_sdiff.mp hv
    exact hloc N rfl rfl _ phase false rfl _ _ _ _ (hd.coverage v hi hb) _ hcell J hJ
  have hl : ℓ*D ≤ Block.width L := by
    have h₀ : 1 ≤ ℓ := by change 1 ≤ (s:ℝ)/M; linarith only [hk,hwide]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hDm (zero_le_one.trans h₀)).trans
      (Block.rounded_width (by linarith only [hm]) h₀).1
  obtain ⟨θ,hθ⟩ := pick hd (belt hscale) hε hun hsp hD hl he (supported hM hk D hwide W ν)
  obtain ⟨u,hu,π,hπ,herr⟩ := table hM hk D hwide W ν θ
  refine ⟨u,hu,π,hπ,herr.trans ?_⟩
  exact (div_le_div_of_nonneg_right (hθ.trans hprice.le) zero_le_two).trans (half_le_self hδ.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match
end

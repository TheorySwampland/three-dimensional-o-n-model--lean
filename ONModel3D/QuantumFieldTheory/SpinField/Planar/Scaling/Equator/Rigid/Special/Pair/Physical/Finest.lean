module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Jump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Freeze.Local

/-! At fixed mesh fraction, the central difference and the successive physical secants converge to one value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical

open Critical NonGaussian MeasureTheory Filter Stress
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid hiding cost
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change
open Displacement
open Shell (mirror mirror_nonneg)
open scoped Topology

variable {ν : Grid.Law} {A ρ : ℝ}
    {Q : FieldLaw 2} {S : LatticeFamily} {p : RealTest} {n : ℕ → ℕ}

theorem finest (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (Response.mesh (n i))) atTop (𝓝 Q))
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (hg : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hρ : 0 < ρ) (j : Fin 3) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ he : 0 < ε, ∃ L : ℝ,
      Tendsto (fun u => increment Q W H k hk (depth A ε) ⟨ε,he⟩ ρ j u / u) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun i =>
        let R := Net.reading W ν H k ((n i:ℝ)*ε) (depth A ε)
        (n i:ℝ)^4 * mirror ν (divergence R j) ⌊ρ*n i⌋₊) atTop (𝓝 L) := by
  filter_upwards [secant hν W H hg hA hρ,grid_local hν W H hg hA hρ,
    Response.Coarse.small] with ε hs hd hw hε
  have hm := depth_one hA hε hw
  obtain ⟨C,_,hc⟩ := hs
  let R (i : ℕ) := Net.reading W ν H k ((n i:ℝ)*ε) (depth A ε)
  let Y (u : ℝ) (i : ℕ) := (n i:ℝ)^3 * mirror ν (jump (R i) j ⌊u*n i⌋₊) ⌊ρ*n i⌋₊ /
    ((⌊u*n i⌋₊:ℝ)/n i)
  have hb := Response.Coarse.tendsto_spacing.const_mul C
  rw [mul_zero] at hb
  refine agreement (Y := Y) hb ?_
  filter_upwards [hc,hd,Response.Coarse.positive] with u hu hd' hu'
  have hv := jump_limit hν hS hp hn hl W H k hk hg hm hρ hu' (a := ⟨ε,hε⟩)
    (hn.eventually hd') j
  have ht := (tendsto_nat_floor_mul_div_atTop hu'.le).comp
    (tendsto_natCast_atTop_atTop.comp hn)
  exact ⟨hv.div ht hu'.ne', (hn.eventually hu).mono fun i hi => hi j⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical
end

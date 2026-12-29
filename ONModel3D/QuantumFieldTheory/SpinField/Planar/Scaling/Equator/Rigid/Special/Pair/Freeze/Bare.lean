module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Freeze.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Freeze.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Freeze.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Net

/-! At any single conformal magnetic cluster, first pass to its
field law at a fixed report width. Only then take a physical secant
and remove the width. Both limits use the original lattice mirror. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Stress
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Selection.Letter.Packet.Field.Radial
open Response (mesh mesh_vanishing)
open scoped Topology RealInnerProductSpace

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {n : ℕ → ℕ} {Δ A ρ : ℝ} {k : ℕ}

theorem bare (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hs : Scales Q Δ) (hc : Conformal (Magnetic.kernel Q) Δ)
    (W : Grid.Window) (Y : Grid.Marks) (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A)
    (hρ : 0 < ρ) (j : Fin 3) :
    ∀ d : ℝ, 0 < d → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
      let U := Grid.Net.reading W ν Y k ((n i:ℝ)*ε) (depth A ε)
      (n i:ℝ)^4 * Shell.mirror ν (Displacement.divergence U j) ⌊ρ*n i⌋₊ < d := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨mesh ∘ n,mesh_vanishing.comp hn,hl⟩
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp hQ
  have s := Interior.system hν hS hp hQ hs hc
  obtain ⟨ho,N,J,hr⟩ := Interior.records hν hS hp hQ
  let R : Spacing := ⟨ρ,hρ⟩
  obtain ⟨δ,C,c,hδ,_,h₀,hb⟩ := Interior.estimate s hr ho hν hS hp hQ hs hc R
  have hw := (Response.Coarse.width_tends A).const_mul 203
  rw [mul_zero] at hw
  refine extract hν W Y hk hA hρ hn j (C := C) (B := Grid.entryPrice W k 2) hδ ?_
  filter_upwards [Response.Coarse.positive,Response.Coarse.depth_large hA,
    hw.eventually_lt_const h₀,grid_local hν W Y hk hA hρ,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with ε hε hM hsmall hbox hhalf
  intro f hf
  let a : Spacing := ⟨ε,hε⟩
  have hm := zero_lt_one.trans_le hM
  let b : Spacing := ⟨203*ε*depth A ε,mul_pos (mul_pos (by norm_num) hε) hm⟩
  have hbc : b.val < c := by
    change 203*ε*depth A ε < c
    rw [mul_assoc]
    exact hsmall
  obtain ⟨g,X,hg',hX,hB,hv,ht,hO,hi,hx⟩ := Report.Mesh.witness s hr ho W Y hν hS hp
    (hn.comp hf.tendsto_atTop) (hl.comp hf.tendsto_atTop) hu hs (a := a) hhalf hk hM
  have hmeasure := hb b hbc X _ hX hB hv ht hO hi j
  refine ⟨g,hg',?_⟩
  filter_upwards [hmeasure,hbox,Response.Coarse.positive] with u hcost hroom hpos
  intro d hde
  have hn' := hn.comp (hf.tendsto_atTop.comp hg'.tendsto_atTop)
  have hh := jump_limit s hr hν hn' hρ hpos (hn'.eventually hroom) X hO j (hx j)
  exact (hh.eventually_lt_const (hcost.trans_lt (lt_add_of_pos_right _ hde))).mono
    (fun _ h => h.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Freeze.Secant
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Freeze.Decay

/-! # Choosing a mesh subsequence before the secant width

On a bad subsequence the width conversion can be fixed first. One
positive secant width then controls the entire extracted tail,
contradicting the violation at every index of the subsequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid hiding cost
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change
open Displacement
open Shell (mirror mirror_nonneg)
open scoped Topology

variable {ν : Grid.Law} {k : ℕ} {A ρ : ℝ}

theorem extract (hν : IsFreeBoundaryState betaChi ν) (W : Window) (Y : Marks)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hρ : 0 < ρ)
    {N : ℕ → ℕ}
    (hn : Tendsto N atTop atTop) (j : Fin 3) {C B δ : ℝ} (hδ : 0 < δ)
    (ht : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ f : ℕ → ℕ, StrictMono f →
      ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ d : ℝ, 0 < d → ∀ᶠ i in atTop,
      let n := N (f (g i))
      let U := Net.reading W ν Y k ((n:ℝ)*ε) (depth A ε)
      (n:ℝ)^3 * mirror ν (jump U j ⌊u*n⌋₊) ⌊ρ*n⌋₊ ≤
        u * ((C*(203*ε*depth A ε)^(3+δ) + C*u) * (B * ε⁻¹^3 * depth A ε^24)) + d) :
    ∀ d : ℝ, 0 < d → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
      let n := N i
      let U := Net.reading W ν Y k ((n:ℝ)*ε) (depth A ε)
      (n:ℝ)^4 * mirror ν (divergence U j) ⌊ρ*n⌋₊ < d := by
  intro d hd
  have hb := (root_decay C B A hδ).const_mul 2
  rw [mul_zero] at hb
  filter_upwards [secant hν W Y hk hA hρ,ht,hb.eventually_lt_const hd] with ε hs hv hl
  obtain ⟨E,_,he⟩ := hs
  let g (u : ℝ) := (C*(203*ε*depth A ε)^(3+δ) + C*u) * (B * ε⁻¹^3 * depth A ε^24)
  have hm : 2*g 0 + E*0 < d := by simpa only [g,mul_zero,add_zero] using hl
  have hg : Continuous (fun u => 2*g u + E*u) := by unfold g; fun_prop
  have hf := (hg.continuousAt.eventually (gt_mem_nhds hm)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  by_contra hbad
  obtain ⟨f,hf',hmiss⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  obtain ⟨r,hr,hv''⟩ := hv f hf'
  obtain ⟨u,hu,hv',hp,hh⟩ := (he.and (hv''.and (Response.Coarse.positive.and hf))).exists
  have hh' : 2*g u + E*u < d := hh
  have hw := sub_pos.mpr hh'
  have ht' := hn.comp (hf'.tendsto_atTop.comp hr.tendsto_atTop)
  obtain ⟨i,hi,hq⟩ := ((ht'.eventually hu).and
    (hv' (u*((d-(2*g u+E*u))/4)) (by positivity))).exists
  exact hmiss (r i) (compare hp hh' (hi j) hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
end

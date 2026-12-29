module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Freeze.Secant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Remove the fixed mesh only after making the physical secant
small. Its Taylor constant is allowed to depend on the fixed mesh. -/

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

theorem root_decay (C B A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ =>
      C * (203*ε*depth A ε) ^ (3+δ) * (B * ε⁻¹^3 * depth A ε^24)) (𝓝[>] 0) (𝓝 0) := by
  let P := C * (203:ℝ)^(3+δ) * B
  have ht := Response.Coarse.tendsto_spacing.rpow_const (Or.inr (half_pos hδ).le)
  rw [Real.zero_rpow (half_pos hδ).ne'] at ht
  have hv := ht.const_mul |P|
  rw [mul_zero] at hv
  refine squeeze_zero_norm' ?_ hv
  filter_upwards [Response.Coarse.positive,Response.Coarse.depth_pos A,
    Response.Coarse.absorb hδ A (27+δ)] with ε hε hm hsmall
  have h₁ : (203*ε*depth A ε) ^ (3+δ) =
      (203:ℝ)^(3+δ) * ε^(3+δ) * depth A ε^(3+δ) := by
    rw [Real.mul_rpow (by positivity) hm.le,Real.mul_rpow (by norm_num) hε.le]
  have h₂ : C * (203*ε*depth A ε) ^ (3+δ) * (B * ε⁻¹^3 * depth A ε^24) =
      P * (ε^δ * depth A ε^(27+δ)) := by
    rw [h₁,Real.rpow_add hε,Real.rpow_add hm,
      show (27:ℝ) = 3 + (24:ℝ) by norm_num,Real.rpow_add hm]
    norm_num only [Real.rpow_ofNat]
    unfold P
    field_simp
  rw [Real.norm_eq_abs,h₂,abs_mul,abs_of_pos (by positivity :
    0 < ε^δ * depth A ε^(27+δ))]
  exact mul_le_mul_of_nonneg_left hsmall (abs_nonneg _)

private theorem compare {u d M J E G : ℝ} (hu : 0 < u)
    (hu' : 2*G + E*u < d) (h : M ≤ 2/u*J+E*u)
    (hj : J ≤ u*G + u*((d-(2*G+E*u))/4)) : M < d := by
  refine (h.trans (add_le_add
    (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 2/u)) le_rfl)).trans_lt ?_
  rw [← mul_add,← mul_assoc,div_mul_cancel₀ _ hu.ne']
  linarith only [hu']

theorem secant_zero (hν : IsFreeBoundaryState betaChi ν) (W : Window) (Y : Marks)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hρ : 0 < ρ)
 {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hn : Tendsto N l atTop) (j : Fin 3) {C B δ : ℝ} (hδ : 0 < δ)
    (ht : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ d : ℝ, 0 < d → ∀ᶠ i in l,
      let n := N i
      let U := Net.reading W ν Y k ((n:ℝ)*ε) (depth A ε)
      (n:ℝ)^3 * mirror ν (jump U j ⌊u*n⌋₊) ⌊ρ*n⌋₊ ≤
        u * ((C*(203*ε*depth A ε)^(3+δ) + C*u) * (B * ε⁻¹^3 * depth A ε^24)) + d) :
    ∀ d : ℝ, 0 < d → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ i in l,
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
  obtain ⟨u,hu,hv',hp,hh⟩ := (he.and (hv.and (Response.Coarse.positive.and hf))).exists
  have hh' : 2*g u + E*u < d := hh
  have hw := sub_pos.mpr hh'
  filter_upwards [hn.eventually hu,hv' (u*((d-(2*g u+E*u))/4)) (by positivity)] with i hi hq
  exact compare hp hh' (hi j) hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Estimate
public import Mathlib.Order.Filter.Curry

/-! Comparison in the order of physical limits. The normalization
uses the actual distance traveled by the displaced lattice reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate
open Discrete.Change.Coarse (trajectory)
open Discrete.Common (TensorWindow)
open Discrete (Raw vector)
open Peak.Wall (initial terminal)
open Shell (mirror)
open Selection.Speed (spacing)
open scoped Topology

variable {ν : Mesh.Grid.Law} {k : ℕ} {α κ A ξ : ℝ}

def width (h t : ℝ) := (spacing t).val * initial h t

def quotient (ν : Mesh.Grid.Law) (V : ℝ → Raw) (j : Fin 3) (h t : ℝ) :=
  plane ν V j h t / width h t

private theorem price {J x b h C : ℝ} (hc : 0 < C) (hh : 0 < h)
    (hb : h/4 ≤ b) (ha : |J - b*x| ≤ C*h^2) :
    dist (J/b) x ≤ 4*C*h := by
  have hp : 0 < b := (by positivity : 0 < h/4).trans_le hb
  rw [Real.dist_eq,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine ha.trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4*C*h)]

theorem agreement (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (D : ℝ) (hp : Mesh.Parameters α κ) (hA : 0 ≤ A)
    (ht : TensorWindow (trajectory ν k hk D α κ A) ξ) (hξ : 0 < ξ)
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} (hs : Tendsto t l atTop) (j : Fin 3) :
    let V := trajectory ν k hk D α κ A
    Tendsto (fun q : ℝ × ι => dist (quotient ν V j q.1 (t q.2))
      (mirror ν (vector (spacing (t q.2)) (V (t q.2)) j) (terminal (t q.2))))
      ((𝓝[>] 0).curry l) (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := estimate hν hk D hp hA ht hξ
  intro V
  have hv : Tendsto (fun q : ℝ × ι => 4*C*q.1) ((𝓝[>] 0).curry l) (𝓝 0) := by
    have h₁ : Tendsto (Prod.fst : ℝ × ι → ℝ) ((𝓝[>] 0).curry l) (𝓝 0) :=
      (tendsto_fst.mono_left curry_le_prod).mono_right nhdsWithin_le_nhds
    simpa only [mul_zero] using h₁.const_mul (4*C)
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hv
  refine eventually_curry_iff.mpr ?_
  filter_upwards [show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin,
    (show Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const
      (by norm_num : (0:ℝ) < 1/8)] with a ha hu
  filter_upwards [hs.eventually (h a ha hu),hs.eventually (Hole.fraction_bounds ha)]
    with i hi hb
  exact price hC ha hb.2.1 (hi j)

theorem quotient_iff (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (D : ℝ) (hp : Mesh.Parameters α κ) (hA : 0 ≤ A)
    (ht : TensorWindow (trajectory ν k hk D α κ A) ξ) (hξ : 0 < ξ)
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} (hs : Tendsto t l atTop)
    (j : Fin 3) (b : ℝ) :
    let V := trajectory ν k hk D α κ A
    Tendsto (fun q : ℝ × ι => quotient ν V j q.1 (t q.2)) ((𝓝[>] 0).curry l) (𝓝 b) ↔
      Tendsto (fun i => mirror ν (vector (spacing (t i)) (V (t i)) j) (terminal (t i)))
        l (𝓝 b) := by
  intro V
  have h := agreement hν hk D hp hA ht hξ hs j
  constructor
  · intro hz
    have h₁ := hz.congr_dist h
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    exact (eventually_curry_iff.mp (Metric.tendsto_nhds.mp h₁ ε he)).exists.choose_spec
  intro hz
  have h₁ : Tendsto (Prod.snd : ℝ × ι → ι) ((𝓝[>] 0).curry l) l :=
    tendsto_snd.mono_left curry_le_prod
  apply (hz.comp h₁).congr_dist
  exact h.congr fun q => dist_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
end

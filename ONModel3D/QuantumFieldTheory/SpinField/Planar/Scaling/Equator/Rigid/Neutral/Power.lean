module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Chord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Order
import UniqueCFT.Analysis.Multiplicative

/-! A single four-point inversion on the product-one surface forces
regular variation of the short-distance two-point function. The two
long legs have prescribed radial product s. The same collapsing chord
has lengths t and s t in the two readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral

open Critical Critical.Interaction Collision Filter NonGaussian
open QFTInfra.Foundation (Point Config)
open Reflect (channel injective)
open Fuse (pair prepend extend)
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hu : 0 < line Q 1)
    (h : Mirror (normalizedKernel Q) 4)

include hν hS hp hQ hu h

theorem Mirror.ratio (s : ℝ) (hs : 0 < s) :
    ∃ q : ℝ, 0 < q ∧ Tendsto (fun t => line Q (s * t) / line Q t) (𝓝[>] 0) (𝓝 q) := by
  obtain ⟨x,a,b,hi,_,hx,ha,hr,ht,hb⟩ := chord hs
  have h₀ : a ≠ 0 := by
    intro he
    have hh : 0 < radius a := hr.symm ▸ inv_pos.mpr (Real.sqrt_pos.mpr hs)
    simp [he, radius] at hh
  have hn : ∀ᶠ t in 𝓝[>] 0, a ≠ b t := by
    filter_upwards [hb,self_mem_nhdsWithin] with t h ht' he
    have hh : 0 < radius (a - b t) := h.2.symm ▸ (Set.mem_Ioi.mp ht')
    simp [he,radius] at hh
  have hm : ∀ᶠ t in 𝓝[>] 0, ∀ i, b t ≠ x i :=
    eventually_all.mpr fun i => ht.eventually (eventually_ne_nhds (ha i))
  obtain ⟨h₁,h₂⟩ := opposite_limits hν hS hp hQ hu ![true,false] hi h₀ ha ht hn
  have hx₁ := two_positive hν hS hp hQ hu hi
  have hx₂ := two_positive hν hS hp hQ hu (injective hi)
  refine ⟨_, div_pos hx₁ hx₂, (h₁.div h₂ hx₂.ne').congr' ?_⟩
  filter_upwards [hb,hn,hm,h₁.eventually_const_lt hx₁] with t ht' ht₁ ht₂ ht₃
  have hy := complete_surface hs hi hx hr ht'.1 ht₁ ha ht₂
  have he := h (extend ![true,false]) _ hy
  have hv := (div_ne_zero_iff.mp ht₃.ne').1
  rw [Pi.div_apply, he, div_div_div_cancel_left₀ _ _ hv,
    inverted_ratio hν hS hp hQ hu hs hr ht'.1 ht₁, ht'.2]

/-- The exponent comes from the collision limit at this single law.
The existence of an all-mesh scaling limit plays no role. -/
theorem Mirror.power :
    ∃ Δ : ℝ, ∀ s : ℝ, 0 < s →
      Tendsto (fun t => line Q (s * t) / line Q t) (𝓝[>] 0) (𝓝 (s ^ (-2 * Δ))) := by
  have hm (a : ℝ) (ha : 0 < a) : Measurable (fun t => line Q (Real.exp t * a)) :=
    ((continuous_line hν hS hp hQ).comp_continuous
      (Real.continuous_exp.mul continuous_const) (fun t => mul_pos (Real.exp_pos t) ha)).measurable
  obtain ⟨c,hc⟩ := UniqueCFT.exists_rpow_of_positive_scale_ratios (line Q) hm
    (h.ratio hν hS hp hQ hu)
  refine ⟨-c / 2, fun s hs => ?_⟩
  rw [show -2 * (-c/2) = c by ring]
  exact hc s hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral

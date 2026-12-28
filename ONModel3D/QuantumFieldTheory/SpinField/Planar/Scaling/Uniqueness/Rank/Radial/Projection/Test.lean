module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Deviation

/-!
# A two-sided finite test for a spectral unit ball

The two scalar comparisons concern the norm and the heat residual.
A passing row is close to the unit ball, and every vector in that
ball is close to a passing row.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Critical MeasureTheory Set Module Filter
open NonGaussian (betaChi)
open Thermal
open Thermal.Crossing (Spectrum)
open Selection.Threshold Selection.Threshold.Transport
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Δ : ↥(clusterLaws ν S p) → ℝ}
    {σ : ↥(clusterLaws ν S p) → Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (x : ↥(clusterLaws ν S p))

open Stress.Insertion.Radial (Raw Word lin energy)
open Stress (magneticExtension)
open Critical.Interaction
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Equator.Rigid (line)
open QFTInfra.Foundation

variable {R : SiteWord → ℝ}

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Submodule ℝ E} {ε δ B : ℝ} {A : Fin 3 → I → I → ℝ}

def size {I : Type*} (A : Fin 3 → I → I → ℝ) (i : I) : ℝ :=
  Real.sqrt (A 0 i i)

def accepted (A : Fin 3 → I → I → ℝ) (δ : ℝ) (i : I) : Prop :=
  deviation A i < 2*δ ∧ size A i < 1+2*δ

structure Tests (W : Submodule ℝ E) (v : I → E) (A : Fin 3 → I → I → ℝ) (δ ε : ℝ) : Prop where
  covers : ∀ x ∈ W, ‖x‖ ≤ 1 → ∃ i, accepted A δ i ∧ ‖v i - x‖ < ε
  sound : ∀ i, accepted A δ i → ∃ x ∈ W, ‖x‖ ≤ 1 ∧ ‖v i - x‖ < ε

theorem shorten {v : E} (hv : v ∈ W) (hd : 0 ≤ δ) (h : ‖v‖ ≤ 1 + δ) :
    ∃ x ∈ W, ‖x‖ ≤ 1 ∧ ‖v - x‖ ≤ δ := by
  have hp : 0 < 1 + δ := by positivity
  let x := (1+δ)⁻¹ • v
  have hx : ‖x‖ ≤ 1 := by
    rw [show x = (1+δ)⁻¹ • v from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact h
  refine ⟨x,W.smul_mem _ hv,hx,?_⟩
  have he : v - x = δ • x := by
    have hi : (1+δ) • x = v := smul_inv_smul₀ hp.ne' v
    rw [← hi,add_smul,one_smul,add_sub_cancel_left]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hd]
  exact mul_le_of_le_one_right hd hx

theorem certify (hB : 0 < B) (hd : 0 < δ) (he : 10*(1+B)*δ ≤ ε)
    {v : I → E} {e : I → ℝ}
    (hc : ∀ y ∈ W, ‖y‖ ≤ 1 → ∃ i, ‖v i - y‖ < δ ∧ e i < δ)
    (hr : ∀ i, ∃ y ∈ W, ‖v i - y‖ ≤ B * e i)
    (ha : ∀ i, |deviation A i - e i| < δ ∧ |size A i - ‖v i‖| < δ) :
    Tests W v A δ ε := by
  have hb : 0 < B*δ := mul_pos hB hd
  constructor
  · intro y hy hn
    obtain ⟨i,hi,hf⟩ := hc y hy hn
    have hu := (abs_lt.mp (ha i).1).2
    have ht := (abs_lt.mp (ha i).2).2
    exact ⟨i,⟨by linarith only [hu,hf],by linarith only [norm_le_norm_sub_add (v i) y,hi,ht,hn]⟩,
      by linarith only [hi,he,hb,hd]⟩
  intro i hi
  have hu := (abs_lt.mp (ha i).1).1
  have ht := (abs_lt.mp (ha i).2).1
  have hf := mul_lt_mul_of_pos_left (show e i < 3*δ by linarith only [hu,hi.1]) hB
  obtain ⟨y,hy,hn⟩ := hr i
  have he' : ‖y‖ ≤ 1 + (3*δ + 3*(B*δ)) := by
    have hh := norm_le_norm_sub_add y (v i)
    rw [norm_sub_rev] at hh
    linarith only [hh,hn,hf,hi.2,ht]
  obtain ⟨w,hw,hw',hl⟩ := shorten hy (by positivity) he'
  have ht' := dist_triangle (v i) y w
  simp only [dist_eq_norm] at ht'
  exact ⟨w,hw,hw',by linarith only [ht',hl,hn,hf,he,hd,hb]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Reflection
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The Hilbert space of positive-time mixed words. It uses the same
completion of a positive Gram form as the magnetic radial space, but
keeps tensor insertions and points at the center of the ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace WardFlux.Plane

open QFTInfra.CFT ScalarStressKernel UniformSpace
open Conservation (Word)

variable (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)

def kernel (a b : Word) : ℝ := by
  classical
  exact if G.IsConformal (fun _ => Δ) then reflectedPairing G a b else 0

theorem kernel_symm (a b : Word) : kernel G Δ a b = kernel G Δ b a := by
  unfold kernel
  split
  · rename_i h
    exact Conservation.pairing_comm h.permutation h.primary a b
  rfl

def form (f g : Word →₀ ℝ) : ℝ :=
  f.sum fun a c => g.sum fun b d => c * d * kernel G Δ a b

theorem form_nonneg (f : Word →₀ ℝ) : 0 ≤ form G Δ f f := by
  by_cases hc : G.IsConformal (fun _ => Δ)
  · have he := Conservation.gram hc.positive (fun a : f.support => a.val) (fun a => f a.val)
    simpa only [form, kernel, ite_eq_left hc, Finsupp.sum,
      ← Finset.sum_attach f.support, Finset.univ_eq_attach] using he
  simp [form, kernel, hc]

def Span (_G : ScalarStressKernel 2 (Fin 2)) (_Δ : ℝ) := Word →₀ ℝ

instance : AddCommGroup (Span G Δ) := inferInstanceAs (AddCommGroup (Word →₀ ℝ))
instance : Module ℝ (Span G Δ) := inferInstanceAs (Module ℝ (Word →₀ ℝ))

def wrap : (Word →₀ ℝ) ≃ₗ[ℝ] Span G Δ := LinearEquiv.refl ℝ _

instance preInner : PreInnerProductSpace.Core ℝ (Span G Δ) where
  inner f g := form G Δ ((wrap G Δ).symm f) ((wrap G Δ).symm g)
  conj_inner_symm f g := by
    unfold form
    rw [Finsupp.sum_comm]
    simp only [starRingEnd_apply, star_trivial]
    refine Finsupp.sum_congr fun a _ => Finsupp.sum_congr fun b _ => ?_
    rw [kernel_symm]
    ring
  re_inner_nonneg f := form_nonneg G Δ _
  add_left f g h := by
    rw [map_add]
    unfold form
    rw [Finsupp.sum_add_index'] <;> simp [add_mul, Finsupp.sum_add]
  smul_left f g c := by
    rw [map_smul]
    unfold form
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, ← mul_assoc]

instance : SeminormedAddCommGroup (Span G Δ) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (Span G Δ) := InnerProductSpace.ofCore (preInner G Δ)

abbrev Space := Completion (Span G Δ)

def ket (a : Word) : Space G Δ := ↑(wrap G Δ (.single a 1))

variable {G Δ}

theorem inner_ket (hg : G.IsConformal (fun _ => Δ)) (a b : Word) :
    ⟪ket G Δ a, ket G Δ b⟫_ℝ = reflectedPairing G a b := by
  rw [ket, ket, Completion.inner_coe]
  change form G Δ ((wrap G Δ).symm _) ((wrap G Δ).symm _) = _
  simp [form, Finsupp.sum_single_index, kernel, hg]

open Insertion

def chartKet (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (a : Radial.Word) : Space G Δ :=
  (a.poleScale Δ)⁻¹ • ket G Δ a.positive

theorem chartKet_inner (hg : G.IsConformal (fun _ => Δ)) (a b : Radial.Word) :
    ⟪chartKet G Δ a, chartKet G Δ b⟫_ℝ = Radial.kernel G Δ a b := by
  rw [chartKet, chartKet, real_inner_smul_left, real_inner_smul_right, inner_ket hg,
    Radial.chart_pairing hg, Radial.kernel, ite_eq_left hg]
  have ha := (a.poleScale_pos Δ).ne'
  have hb := (b.poleScale_pos Δ).ne'
  field_simp

def includeSpan (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) :
    Radial.Span G Δ →ₗ[ℝ] Space G Δ :=
  (Finsupp.linearCombination ℝ (chartKet G Δ)).comp (Radial.wrap G Δ).symm.toLinearMap

theorem includeSpan_inner (hg : G.IsConformal (fun _ => Δ)) (f g : Radial.Span G Δ) :
    ⟪includeSpan G Δ f, includeSpan G Δ g⟫_ℝ = ⟪f, g⟫_ℝ := by
  change _ = Radial.form G Δ ((Radial.wrap G Δ).symm f) ((Radial.wrap G Δ).symm g)
  simp only [includeSpan, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Finsupp.linearCombination_apply, Finsupp.sum, Radial.form, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, chartKet_inner hg, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def embed (hg : G.IsConformal (fun _ => Δ)) : Radial.Space G Δ →L[ℝ] Space G Δ :=
  ((includeSpan G Δ).mkContinuous 1 fun f => by
    rw [one_mul]
    apply le_of_eq
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, includeSpan_inner hg, real_inner_self_eq_norm_sq]
  ).fromCompletion

theorem embed_vector (hg : G.IsConformal (fun _ => Δ)) (a : Radial.Word) :
    embed hg (Radial.vector G Δ a) = chartKet G Δ a := by
  change embed hg (↑(Radial.wrap G Δ (.single a 1))) = _
  unfold embed
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  change includeSpan G Δ _ = _
  simp [includeSpan]

/-- Retain the part visible to radial magnetic words. -/
def project (hg : G.IsConformal (fun _ => Δ)) : Space G Δ →L[ℝ] Radial.Space G Δ :=
  ContinuousLinearMap.adjoint (embed hg)

theorem inner_project (hg : G.IsConformal (fun _ => Δ)) (v : Space G Δ)
    {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n} (hx : Radial.Good x) :
    ⟪project hg v, Radial.state G Δ l x⟫_ℝ = ⟪v, chartKet G Δ (hx.word l)⟫_ℝ := by
  rw [project, ContinuousLinearMap.adjoint_inner_left, Radial.state, dite_eq_left hx,
    embed_vector]

end WardFlux.Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

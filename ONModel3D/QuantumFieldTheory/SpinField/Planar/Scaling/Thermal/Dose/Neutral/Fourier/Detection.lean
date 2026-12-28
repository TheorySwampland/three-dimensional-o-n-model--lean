module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Inversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Projection

/-! Neutral cosine words alone separate real invariant
contractions. All signs used below are the original unit charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Leg (Magnetic Geometry)
open Uniqueness.Rank.Radial hiding step
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d : ℝ} {m k : ℕ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : FieldLaw 2} {μ : Spectrum}

theorem test {c : Spin.Color m → ℝ} (hc : Spin.Invariant c) (f : Spin.Color m → ℝ)
    (hf : ∀ q : Fin m → Bool, charge q = 0 → ∑ i, (product q i).re * f i = 0) :
    ∑ i, c i * f i = 0 := by
  apply mul_right_cancel₀ (show (2:ℝ)^m ≠ 0 by positivity)
  rw [Finset.sum_mul,zero_mul]
  conv_lhs =>
    enter [2,i]
    rw [mul_right_comm,← expand hc i,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ => ?_
  simp only [mul_assoc,← Finset.mul_sum]
  by_cases hq : charge q = 0
  · rw [hf q hq,mul_zero]
  rw [zero hc hq,Complex.zero_re,zero_mul]

def cosine (K : Kernel 2) (Δ : ℝ) (p : Config 2 m) (q : Fin m → Bool) : Magnetic K Δ :=
  ∑ i, (product q i).re • state (magneticExtension K) Δ i p

theorem cosine_test (x : Magnetic K Δ) (p : Config 2 m) (q : Fin m → Bool) :
    ⟪x,cosine K Δ p q⟫_ℝ =
      ∑ i, (product q i).re * ⟪x,state (magneticExtension K) Δ i p⟫_ℝ := by
  simp only [cosine,inner_sum,real_inner_smul_right]

structure Label (k : ℕ) where
  p : Config 2 (2*(k+1))
  good : Good p
  q : Fin (2*(k+1)) → Bool
  neutral : charge q = 0

def Label.read (a : Label k) (K : Kernel 2) (Δ : ℝ) : Magnetic K Δ := cosine K Δ a.p a.q

variable {x : Magnetic K Δ} (hc : ⟪x,Dipole.vacuum K Δ⟫_ℝ = 0)
    (hz : ∀ k (a : Label k), ⟪x,a.read K Δ⟫_ℝ = 0)

include hc hz

private theorem even {p : Config 2 m} (hp : Good p) (he : Even m)
    (q : Fin m → Bool) (hn : charge q = 0) :
    ⟪x,cosine K Δ p q⟫_ℝ = 0 := by
  obtain ⟨k,hk⟩ := he
  cases k with
  | zero =>
    obtain rfl : m = 0 := hk
    have hp' : p = Dipole.emptyWord.point := funext fun i => Fin.elim0 i
    have hq (i : Spin.Color 0) : i = Dipole.emptyWord.label := funext fun j => Fin.elim0 j
    rw [Dipole.vacuum,vector_eq_state] at hc
    rw [cosine_test]
    exact Finset.sum_eq_zero fun i _ => by rw [hq i,hp']; exact mul_eq_zero_of_right _ hc
  | succ k =>
    obtain rfl : m = 2*(k+1) := by omega
    exact hz k ⟨p,hp,q,hn⟩

theorem detects (a : Spin.Test) : ⟪x,Leg.Insert.contracted K Δ a⟫_ℝ = 0 := by
  simp only [Leg.Insert.contracted,inner_sum,real_inner_smul_right,vector_eq_state]
  by_cases h : ∃ i, a.c i ≠ 0
  · obtain ⟨i,hi⟩ := h
    refine test a.fixed _ fun q hq => ?_
    exact (cosine_test x a.a.point q).symm.trans
      (even hc hz a.a.good (Leg.Insert.colors a.fixed hi).1 q hq)
  push Not at h
  simp only [h,zero_mul,Finset.sum_const_zero]

theorem separate (hx : x ∈ Leg.Insert.neutral K Δ) : x = 0 := by
  have h : Leg.Insert.neutral K Δ ≤ (ℝ ∙ x)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨a,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (detects hc hz a)
  exact inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier
end

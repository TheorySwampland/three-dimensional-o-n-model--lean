module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Mirror.Span

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Word

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (Whole step step_norm step_vacuum step_positive)
open Time (TestedSpan)
open scoped ComplexInnerProductSpace Real
local notation "Config" => SpinConfiguration 2
local notation "Ω(" v ")" => UniqueCFT.Entropy.Planar.vacuum face (ProbabilityMeasure.toMeasure v)

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {j : Fin 3} {b : Bool} {m : ℤ} {v : Whole ν} {T : Whole ν →L[ℂ] Whole ν}

/-- The endpoint can be read from either direction of time, by
reversing the insertion order and taking each matrix adjoint. -/
def Prepared (hν : IsFreeBoundaryState betaChi ν) (b : Bool) (j : Fin 3) (m : ℤ)
    (v : Whole ν) : Prop :=
  ∃ (n : ℕ) (A : Whole ν →L[ℂ] Whole ν),
    Nonempty (TestedSpan hν b j m n A) ∧ Nonempty (TestedSpan hν b j m n (star A)) ∧
      A (Ω(ν)) = v

def Damped (hν : IsFreeBoundaryState betaChi ν) (b : Bool) (j : Fin 3) (m : ℤ)
    (v : Whole ν) : Prop :=
  ∃ (k : ℕ) (u : Whole ν), 0 < k ∧ Prepared hν b j m u ∧ (step hν ^ k) u = v

private theorem one_eq (ν : ProbabilityMeasure Config) :
    star (1 : Whole ν →L[ℂ] Whole ν) = 1 := star_one (Whole ν →L[ℂ] Whole ν)

private theorem reverse_word {H : Type*} [Monoid H] [StarMul H] (A B S : H)
    (h : IsSelfAdjoint S) (k : ℕ) :
    star (A * S ^ k * B) = star B * S ^ k * star A := by
  rw [star_mul,star_mul,star_pow,h,mul_assoc]

theorem prepared_one (h : Time.Tested hν b j m 1) : Prepared hν b j m (Ω(ν)) := by
  refine ⟨0,1,⟨h.toTestedSpan⟩,?_,rfl⟩
  rw [one_eq ν]
  exact ⟨h.toTestedSpan⟩

theorem damped_vacuum (h : Time.Tested hν b j m 1) : Damped hν b j m (Ω(ν)) :=
  ⟨1,_,Nat.one_pos,prepared_one h,by rw [pow_one,step_vacuum]⟩

theorem apply_damped (hj : j ≠ 0) (A : Time.Tested hν b j m T) (A' : Time.Tested hν b j m (star T))
    (hv : Damped hν b j m v) : Prepared hν b j m (T v) := by
  obtain ⟨k,u,hk,⟨n,B,⟨d⟩,⟨d'⟩,rfl⟩,rfl⟩ := hv
  refine ⟨_,T * step hν ^ k * B,⟨TestedSpan.comp hj A.toTestedSpan d hk⟩,?_,rfl⟩
  have he : star (T * step hν ^ k * B) = star B * step hν ^ k * star T :=
    reverse_word T B (step hν) (step_positive hν).isSelfAdjoint k
  rw [he,show 0+2*k+n = n+2*k+0 by omega]
  exact ⟨TestedSpan.comp hj d' A'.toTestedSpan hk⟩

theorem prepare (hj : j ≠ 0) (h : Time.Tested hν b j m 1)
    (hv : Damped hν b j m v) : Prepared hν b j m v :=
  apply_damped hj h (by rw [one_eq ν]; exact h) hv

theorem delay (hj : j ≠ 0) (h : Time.Tested hν b j m 1)
    (hv : Damped hν b j m v) {k : ℕ} (hk : 0 < k) :
    Damped hν b j m ((step hν ^ k) v) :=
  ⟨k,v,hk,prepare hj h hv,rfl⟩

theorem extend (hj : j ≠ 0) (h : Time.Tested hν b j m 1)
    (hv : Damped hν b j m v) (k : ℕ) : Prepared hν b j m ((step hν ^ k) v) := by
  by_cases hk : k = 0
  · rw [hk,pow_zero]
    exact prepare hj h hv
  exact prepare hj h (delay hj h hv (Nat.pos_of_ne_zero hk))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Word
end

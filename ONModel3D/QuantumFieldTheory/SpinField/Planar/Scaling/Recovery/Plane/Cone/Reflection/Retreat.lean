module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Reflection.Difference

/-! Diagonal clearance permits moving the initial displacement
backward before applying the Hankel difference estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState translate)
open Stress.Fixed.Gap.Report (Test)

theorem height_other (i : Fin 2) {s : ℤ} (hs : s = 1 ∨ s = -1) (w : Site) (n : ℤ) :
    height i s (w+n • step i (-s)) = height i s w := by
  rw [height_add]
  have hi := Fin.succ_ne_zero i
  rcases hs with rfl | rfl <;>
    simp [height,step,Critical.diagonalStep,Pi.smul_apply,hi,Ne.symm hi]

theorem delta_shift (f : ℕ → ℝ) (h N a n : ℕ) :
    (delta h^N) (fun j => f (j+a)) n = (delta h^N) f (n+a) := by
  induction N generalizing n with
  | zero => simp only [pow_zero,one_apply_eq_self]
  | succ N ih =>
    simp only [pow_succ',mul_apply_eq_comp,delta_apply,ih,
      show n+h+a = n+a+h by ac_rfl]

theorem retreat_step (i : Fin 2) (s : ℤ) (w : Site) (a j : ℕ) :
    (-(2*(a:ℤ))) • step i s + w + ((2*(j+a):ℕ):ℤ) • step i s =
      w + ((2*j:ℕ):ℤ) • step i s := by
  push_cast
  rw [mul_add,add_smul,neg_smul]
  abel

/-- Use the available clearance to estimate the differences starting
from the original displacement. -/
theorem cross_difference_at {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hr : IsReflectionPositiveState ν.toMeasure) (i : Fin 2)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (q : ℤ) (w : Site) (L h N k : ℕ)
    {A B : Set Site} (hA : A.Finite) (hB : B.Finite)
    (hleft : ∀ x ∈ A, height i s x ≤ q)
    (hright : ∀ x ∈ B, q+4*(N:ℤ)*L ≤ height i s (w+x))
    {F G : SpinConfiguration 2 → ℝ} {K M : ℝ} (hF : Test F K) (hG : Test G M)
    (hdF : DependsOn F A) (hdG : DependsOn G B) :
    let C (j : ℕ) := ∫ σ, F σ * G (translate (w+((2*j:ℕ):ℤ) • step i s) σ) ∂ν.toMeasure
    |(delta h^N) C k| ≤ ((K+M)^2/2) * ((h:ℝ)/(L+1))^N := by
  intro C
  let d := N*L
  let w' := (-(2*(d:ℤ))) • step i s + w
  have hright' (x : Site) (hx : x ∈ B) : q ≤ height i s (w'+x) := by
    rw [show w'+x = (-(2*(d:ℤ))) • step i s + (w+x) from add_assoc _ _ _,
      height_add,height_zsmul_step i hs]
    have hh : q+4*(d:ℤ) ≤ height i s (w+x) := by
      simpa only [d,Nat.cast_mul,mul_assoc] using hright x hx
    linarith only [hh]
  let C' (j : ℕ) := ∫ σ, F σ * G (translate (w'+((2*j:ℕ):ℤ) • step i s) σ) ∂ν.toMeasure
  have hC : C = fun j => C' (j+d) := by
    funext j
    simp only [C,C',w',retreat_step]
  rw [hC,delta_shift]
  simpa only [C',d,Nat.add_comm k] using
    (cross_difference hr i hs q w' hA hB hleft hright' hF hG hdF hdG L h N k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end

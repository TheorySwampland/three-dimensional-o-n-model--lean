module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Loop

/-! Cover the first exit of a rooted loop by small cubes. The root
can lie in the depleted region, since the time comparison only uses
cubes around the exit surface. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Thermal.Length.Arrival
open Chosen (graph Law)
open scoped ENNReal Classical

variable {N i j t r m : ℕ} {o z : Site} {q : ↥(box N) → ℝ} {a b x y : ↥(box N)}

open Scaling.Record.Contact (WeakHit)
open Qualification (amplitude amplitude_pos)

variable {ν : Law} {B U : ℕ} {K C : ℝ}

theorem closed (hν : IsFreeBoundaryState betaChi ν) (hB : 10 ≤ B) (hK : 0 < K)
    (hs : Scale ν i j C) (hij : i ≤ j) (ht : ∀ z, WeakHit ν B K N i z)
    (hr : Room N o r) (hsize : 4*(2^i + (B+1)*2^i) ≤ r)
    (hU : 1 ≤ U) (hu : 2*r ≤ U*2^i)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hc : Clean q o r) (hx : dist x.val o ≤ 2^i) :
    visit (graph N) q x x (outside o r) ≤
      ENNReal.ofReal ((U:ℝ)^3 * (K * 21^3 * C) * amplitude ν (2^j)) := by
  have hd : 1 ≤ (2:ℕ)^i := one_le_pow₀ one_le_two
  have hd' : 4*(2:ℝ)^i ≤ r := by exact_mod_cast (show 4*(2:ℕ)^i ≤ r by omega)
  have hp : 0 < (2:ℝ)^i := by positivity
  have hx' : ¬ outside o r x := not_le.mpr (by linarith only [hd',hp,hx])
  rw [← read_one,mul_assoc ((U:ℝ)^3),ENNReal.ofReal_mul (by positivity)]
  refine cover hq hx' hd (by omega) hU hu 1 fun z hz hl => ?_
  have h₁ : Shell o z r (2^i) ((B+1)*2^i) := ⟨hz,hl,hsize⟩
  have h₂ : Shell o z r (2^i) (B*2^i) := by
    refine ⟨hz,hl,?_⟩
    rw [Nat.add_mul] at hsize
    omega
  have hf := h₁.far (show 4 * dist x.val o ≤ r by linarith only [hd',hx]) (by omega)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_two,add_mul,one_mul] at hf
  rw [read_one]
  exact loop hν hB hK hs hij (ht z) (h₂.clear hq hq' hc hr) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
end

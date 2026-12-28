module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Mass
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Axial

/-! A reflected pairing between two different positive insertions.
The two squares may have unrelated radii and charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical
open Wall (Observable vacuum)
open Stress.Fixed.Construction.Displacement (coord_le)
open Mixing (reflection)
open Positive.Opposite (turn reverse)
open Axial (origin far shifted)
open Delete

set_option maxHeartbeats 500000 in
theorem cut {h t p : ℕ} (hh : 1 ≤ h) (ht : 1 ≤ t) (hp : h < p)
    (K : Kernel ↥(square h)) (J : Kernel ↥(square t)) :
    (∫ σ, read h K σ * read t (transpose J) (shift (origin p) σ) ∂vacuum) =
      reflection (read h K) (read t J) p := by
  let H : Observable := ⟨fun σ => read h K (shift (-(origin p)) σ),
    (read h K).continuous.comp (continuous_shift _)⟩
  have hd : DependsOn H (square t : Set Site)ᶜ := by
    intro σ τ e
    apply read_depends hh K
    intro x hx
    refine e (-(origin p)+x) ?_
    intro hz
    have hu := (coord_le hx 2).2
    have hv : (-(origin p) + x) 2 = 0 := (Finset.mem_filter.mp hz).2
    simp only [origin,Pi.add_apply,Pi.neg_apply,Pi.single_eq_same] at hv
    omega
  have hs (σ : SpinConfiguration 2) : H (shift (origin p) σ) = read h K σ := by
    change read h K (shift (-(origin p)) (shift (origin p) σ)) = _
    refine congrArg (read h K) ?_
    funext x
    exact congrArg σ (add_neg_cancel_left (origin p) x)
  have hu := Wall.pull (A := square t) (read t (transpose J)) H.continuous.measurable hd
    (Wall.integrable H)
  have hv := Wall.pull (A := square t) (reverse (read t J)) H.continuous.measurable hd
    (Wall.integrable H)
  rw [Opposite.predict_transpose ht (transpose J),show transpose (transpose J) = J from rfl] at hu
  have he := hu.trans hv.symm
  rw [← Axial.displaced p (fun σ => read t (transpose J) σ * H σ),
    ← Axial.displaced p (fun σ => reverse (read t J) σ * H σ)] at he
  refine Eq.trans ?_ (he.trans ?_)
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [hs,mul_comm]
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    change read t J (turn (shift (origin p) σ)) * H (shift (origin p) σ) = _
    rw [hs,Axial.shift_turn,mul_comm]

/-- One leg with its own ground-state normalization. -/
def weight (d : ℝ) (m j : ℕ) := (2:ℝ)^d * ((2:ℝ)^(m+j))^d

theorem weight_eq (d : ℝ) (m j : ℕ) : weight d m j = far m ^ d * Axial.width j ^ (-d) := by
  rw [weight,far,Axial.width,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv,
    pow_add,pow_add,pow_one,Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)]
  ring

private theorem multiply (d e x y : ℝ) (m j k : ℕ) :
    Axial.width j ^ (-d) * x * (far m ^ (2*e) * (Axial.width k ^ (-e) * y)) =
      far m ^ (e-d) * (weight d m j * weight e m k) * (x*y) := by
  have hf : 0 < far m := by unfold far; positivity
  rw [weight_eq,weight_eq,show 2*e = (e-d)+d+e by ring,Real.rpow_add hf,Real.rpow_add hf]
  ring

variable {ι : Type*} {N : ι → ℕ} {K J : Family N Axial.width}

/-- The outer leg carries the residual power if the charges have different dimensions. -/
theorem factor {m j k : ℕ} {i : ι} {d e : ℝ} {X Y : Observable}
    (hh : 1 ≤ size (Axial.width j) (N i)) (ht : 1 ≤ size (Axial.width k) (N i))
    (hs : size (Axial.width j) (N i) < 2^m*N i)
    (hx : ∀ σ, X σ = Axial.width j ^ (-d) * sample K j i σ)
    (hy : ∀ σ, Y σ = far m ^ (2*e) * shifted N J e (far m) k i σ) :
    (∫ σ, X σ * Y σ ∂vacuum) = far m ^ (e-d) * (weight d m j * weight e m k) *
      reflection (sample K j i) (sample J k i) (2^m * N i) := by
  refine Eq.trans ?_ (congrArg (far m ^ (e-d) * (weight d m j * weight e m k) * ·)
    (cut hh ht hs (K j i) (J k i)))
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [hx,hy,Axial.shifted_eq]
  exact multiply ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end

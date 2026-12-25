module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.SpectralKernel
public import Mathlib.Tactic.FinCases

/-! The two mirrors of a homogeneous kernel in summable/laplacian.md, read as
reflection positive kernels of a time and a transverse displacement. The time of
the diagonal mirror is the sum of the first two coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.Critical.Rotation (EnergyPoint Plane)
open QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum (place)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinatePacketTransverse_apply)

variable {B : Point 2 → ℝ} {K : ℝ → Plane → ℝ}

theorem place_vector (t : ℝ) (y : Plane) : place t y = ![t,y 0,y 1] := by
  funext i
  rw [place,coordinatePacketTransverse_apply]
  fin_cases i <;> simp [QuantumFieldTheory.SpinField.Critical.Rotation.axis,
    Fin.succAbove]

theorem Homogeneous.second (h : Homogeneous B) (a b c : ℝ) : B ![a,-b,c] = B ![a,b,c] := by
  rw [← h.flip 1 ![a,b,c]]
  congr 1
  funext i
  fin_cases i <;> simp [Function.update]

theorem Homogeneous.third (h : Homogeneous B) (a b c : ℝ) : B ![a,b,-c] = B ![a,b,c] := by
  rw [← h.flip 2 ![a,b,c]]
  congr 1
  funext i
  fin_cases i <;> simp [Function.update]

theorem Homogeneous.swap (h : Homogeneous B) (a b c : ℝ) : B ![b,a,c] = B ![a,b,c] := by
  rw [← h.perm (Equiv.swap 0 1) ![a,b,c]]
  congr 1
  funext i
  fin_cases i <;> simp [Equiv.swap_apply_def]

theorem Homogeneous.exchange (h : Homogeneous B) (a b c : ℝ) : B ![a,c,b] = B ![a,b,c] := by
  rw [← h.perm (Equiv.swap 1 2) ![a,b,c]]
  congr 1
  funext i
  fin_cases i <;> simp [Equiv.swap_apply_def]

/-- Reflection positivity and the scaling of the axial values bound the kernel. -/
theorem TimePositive.of_scale (hc : ContinuousOn (Function.uncurry K) {w | 0 < w.1})
    (he : ∀ t y, K t (-y) = K t y)
    (hp : ∀ (I : Type) [Fintype I] (s : I → ℝ) (y : I → Plane) (c : I → ℝ),
      (∀ i, 0 < s i) → 0 ≤ ∑ i, ∑ j, c i * c j * K (s i + s j) (y i - y j))
    (hs : ∀ t : ℝ, 0 < t → K t 0 = K 1 0 / t^5) : TimePositive K := by
  have hm (t : ℝ) (ht : 0 < t) (y : Plane) : |K t y| ≤ K t 0 := by
    have hh (e : ℝ) := hp (Fin 2) (fun _ => t/2) ![y,0] ![1,e] fun _ => half_pos ht
    have h₁ := hh 1
    have h₂ := hh (-1)
    simp only [add_halves,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,sub_self,
      sub_zero,zero_sub,he] at h₁ h₂
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨hc,he,fun d hd => ⟨K 1 0 / d^5,fun t ht y => ?_⟩,hp⟩
  have hz := (abs_nonneg _).trans (hm 1 one_pos 0)
  rw [show K 1 0 / d^5 = K 1 0 * (d^5)⁻¹ from div_eq_mul_inv _ _]
  refine (hm t (hd.trans_le ht) y).trans ?_
  rw [hs t (hd.trans_le ht),div_eq_mul_inv]
  gcongr

theorem Homogeneous.dilate (h : Homogeneous B) {t : ℝ} (ht : 0 < t) {a b c : ℝ}
    (ha : a ≠ 0) : B ![t*a,t*b,t*c] = B ![a,b,c] / t^5 := by
  rw [← h.scale t ht ![a,b,c] fun he => ha (congrFun he 0)]
  congr 1
  funext i
  fin_cases i <;> simp

theorem Homogeneous.continuous_map (h : Homogeneous B) {f : ℝ × Plane → Point 2}
    (hf : Continuous f) (hz : ∀ w : ℝ × Plane, 0 < w.1 → f w ≠ 0) :
    ContinuousOn (fun w => B (f w)) {w | 0 < w.1} :=
  h.continuous.comp hf.continuousOn fun w hw => hz w hw

/-- The kernel seen from the coordinate mirror. -/
theorem Homogeneous.time (h : Homogeneous B) : TimePositive fun t y => B (place t y) := by
  simp only [place_vector]
  refine .of_scale (h.continuous_map (f := fun w => ![w.1,w.2 0,w.2 1]) (by fun_prop) fun w hw he =>
    hw.ne' (congrFun he 0)) (fun t y => ?_) (fun I _ s y c hs => ?_) fun t ht => ?_
  · simp only [PiLp.neg_apply]
    rw [h.second,h.third]
  · simpa using h.axis I (fun i => ![s i,y i 0,y i 1]) c hs
  · simpa using h.dilate ht (a := 1) (b := 0) (c := 0) one_ne_zero

/-- The kernel seen from the diagonal mirror. -/
def diagonalKernel (B : Point 2 → ℝ) (t : ℝ) (y : Plane) : ℝ :=
  B ![(t + y 0)/2,(t - y 0)/2,y 1]

theorem Homogeneous.diagonal_time (h : Homogeneous B) : TimePositive (diagonalKernel B) := by
  unfold diagonalKernel
  refine .of_scale (h.continuous_map (f := fun w => ![(w.1 + w.2 0)/2,(w.1 - w.2 0)/2,w.2 1])
    (by fun_prop) fun w hw he => ?_) (fun t y => ?_) (fun I _ s y c hs => ?_) fun t ht => ?_
  · have h₀ := congrFun he 0
    have h₁ := congrFun he 1
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Pi.zero_apply] at h₀ h₁
    linarith
  · simp only [PiLp.neg_apply]
    rw [h.third,← h.swap]
    congr 2
    · ring
  · have hh := h.diagonal I (fun i => ![(s i + y i 0)/2,(s i - y i 0)/2,y i 1]) c fun i => by
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
      linarith [hs i]
    refine hh.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    congr 2
    funext k
    fin_cases k
    · simp
      ring
    · simp
      ring
    · simp
  · simpa [div_eq_mul_inv] using h.dilate ht (a := 1/2) (b := 1/2) (c := 0) (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end

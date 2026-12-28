module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Exterior

/-!
# Squared magnetic window bounds in a free volume with a hole

The hole can meet the support of the zero coefficients. All nonzero
terms of the finite expansion are compared with the original state.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian StatisticalMechanics
open WallGate (Cost outside)
open ContactGrid

namespace SmallWindow

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site}
    {m r n : ℕ} {C A : ℝ} {F : Observable}

/-- The finite-volume estimate for a polynomial, without passing to a
thermodynamic limit. -/
theorem polynomial_volume_square (hν : IsFreeBoundaryState betaChi ν)
    {Y : Finset (Fin m → Site)} {q : (Fin m → Site) → ℝ}
    (hy : ∀ y ∈ Y, q y ≠ 0 → ∀ i, y i ∈ Λ)
    (z : Spacing → Spacing) (b : Spacing) (l : Fin m → Fin 2) :
    (∫ σ, |polynomial z b l Y q σ| ∂(volumeLaw betaChi Λ 0 (exterior 0)).toMeasure)^2 ≤
      ∫ σ, (polynomial z b (fun _ => 0) Y (fun y => |q y|) σ)^2 ∂ν.toMeasure := by
  refine (integral_abs_sq_le _ (polynomial_continuous z b l Y q)).trans ?_
  rw [polynomial_square, polynomial_square]
  refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
  by_cases ha : q u = 0
  · simp [ha]
  by_cases hb : q v = 0
  · simp [hb]
  have huv : ∀ i, Fin.append u v i ∈ Λ := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact hy u hu ha j
    · rw [Fin.append_right]
      exact hy v hv hb j
  have he : Fin.append (fun _ : Fin m => (0 : Fin 2)) (fun _ : Fin m => 0) = fun _ => 0 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, he]
  exact mul_le_mul_of_nonneg_left
    (spinKernel_volume_limit_le (Ω := fun _ => Λ) hν tendsto_const_nhds
      (.of_forall fun _ => huv) z b _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem packet_volume_square (hν : IsFreeBoundaryState betaChi ν)
    {Y : Fin m → Finset Site} {g : Fin m → Site → ℝ}
    (hy : ∀ i y, y ∈ Y i → g i y ≠ 0 → y ∈ Λ)
    (z : Spacing → Spacing) (b : Spacing) (l : Fin m → Fin 2) :
    (∫ σ, |packet z b l Y g σ| ∂(volumeLaw betaChi Λ 0 (exterior 0)).toMeasure)^2 ≤
      ∫ σ, (packet z b (fun _ => 0) Y (fun i y => |g i y|) σ)^2 ∂ν.toMeasure := by
  rw [packet_polynomial, packet_polynomial]
  simpa only [packetCoeff_abs] using polynomial_volume_square (Y := Fintype.piFinset Y)
    (q := packetCoeff b g) hν (Λ := Λ) (fun y hq he i =>
      hy i _ (Fintype.mem_piFinset.mp hq i) (packetCoeff_active he i)) z b l

theorem window_volume_square (hν : IsFreeBoundaryState betaChi ν)
    {Y : Finset Site} {g : Site → ℝ}
    (hy : ∀ y ∈ Y, g y ≠ 0 → y ∈ Λ)
    (z : Spacing → Spacing) (b : Spacing) (i : Fin 2) :
    (∫ σ, |window z b i Y g σ| ∂(volumeLaw betaChi Λ 0 (exterior 0)).toMeasure)^2 ≤
      ∫ σ, (window z b 0 Y (fun y => |g y|) σ)^2 ∂ν.toMeasure := by
  simpa only [packet, Fin.prod_univ_one] using packet_volume_square
    (m := 1) (Y := fun _ => Y) (g := fun _ => g) (Λ := Λ) hν (fun _ => hy) z b (fun _ => i)

/-- A finite exterior comparison retaining one inner prediction and a
single joint magnetic moment in the original infinite state. -/
theorem packet_exterior_prediction (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hn : 8 * r ≤ 4 * n) (hC : 0 < C) (hA : 0 < A)
    (hc : Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (ha : Cost betaChi (box (4*n) \ box (4*r)) (box (4*n) \ box (8*r)) (cubeWall (4*r+1)) A)
    (hf : IsBoundedObservable F) (hs : DependsOn F (box r : Set Site))
    {Y : Fin m → Finset Site} {g : Fin m → Site → ℝ}
    (hy : ∀ i y, y ∈ Y i → g i y ≠ 0 → y ∈ box (4*n) \ box (8*r))
    (z : Spacing → Spacing) (b : Spacing) (l : Fin m → Fin 2) :
    prediction (F * packet z b l Y g) n ≤
      C * A * prediction F r *
      Real.sqrt (∫ σ, (packet z b (fun _ => 0) Y (fun i y => |g i y|) σ)^2 ∂ν.toMeasure) := by
  refine (exterior_prediction hr hn hC hA hc ha hf hs (packet_bounded z b l Y g)
    (packet_dependsOn z b l hy)).trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_pos hC hA).le (prediction_nonneg _ _)))
  have hh (i y) (h : y ∈ Y i) (h' : g i y ≠ 0) : y ∈ box (4*n) \ box (4*r) := by
    obtain ⟨hy₁, hy₂⟩ := Finset.mem_sdiff.mp (hy i y h h')
    exact Finset.mem_sdiff.mpr ⟨hy₁, fun hx => hy₂ (Cut.box_subset (by omega) hx)⟩
  exact Real.le_sqrt_of_sq_le (packet_volume_square hν hh z b l)

theorem window_exterior_prediction (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hn : 8 * r ≤ 4 * n) (hC : 0 < C) (hA : 0 < A)
    (hc : Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (ha : Cost betaChi (box (4*n) \ box (4*r)) (box (4*n) \ box (8*r)) (cubeWall (4*r+1)) A)
    (hf : IsBoundedObservable F) (hs : DependsOn F (box r : Set Site))
    {Y : Finset Site} {g : Site → ℝ}
    (hy : ∀ y ∈ Y, g y ≠ 0 → y ∈ box (4*n) \ box (8*r))
    (z : Spacing → Spacing) (b : Spacing) (i : Fin 2) :
    prediction (F * window z b i Y g) n ≤
      C * A * prediction F r *
      Real.sqrt (∫ σ, (window z b 0 Y (fun y => |g y|) σ)^2 ∂ν.toMeasure) := by
  have hp : packet z b (fun _ : Fin 1 => i) (fun _ => Y) (fun _ => g) = window z b i Y g := by
    funext σ
    rw [packet, Fin.prod_univ_one]
  simpa only [hp, packet, Fin.prod_univ_one] using packet_exterior_prediction
    (m := 1) (Y := fun _ => Y) (g := fun _ => g) hν hr hn hC hA hc ha hf hs
    (fun _ => hy) z b (fun _ => i)

end SmallWindow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end

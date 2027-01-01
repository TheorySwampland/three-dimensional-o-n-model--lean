module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Physical.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Physical.Jump
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform finite prediction decay in the reported letters, independent of the spacing of the hidden spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Physical

open Finset MeasureTheory
open UniqueCFT.Report (Law Reads)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open Chain.Scale.Report.Gain.Carrier (Reported reader repeated_read)
open Chain.Scale.Report.Gain.Carrier.Balance (crop atSite atSite_inj move_inside)
open Chain.Scale.Report.Gain.Carrier.Tier (sum_inj)
open Chain.Scale.Report.Gain.Temporal (near_support remote_support)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open StatisticalMechanics (move shift)
open Word.Survey (Sheet innerSheet)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] {L n m j N : ℕ} {P : Sensor A 0 L}
    {f : Word A n → ℝ} {e : Site} {ν : ProbabilityMeasure Ω} {κ δ : ℝ}

open Critical NonGaussian
open Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing (jump)
open StatisticalMechanics (continuous_shift)

theorem scales {K : ℕ} (hK : 1 ≤ K) (h : 8*K*(n+j+m+2) ≤ N) (L : ℕ) :
    j+m+n ≤ N/2 ∧
    (n+j+1)*width L+1+m*width L ≤ (n+j+m+2)*width L ∧
    2*(K*((n+j+m+2)*width L)) ≤ N/4*width L ∧
    (((N/4*width L-1:ℕ):ℝ)+L < (width L:ℝ)*((N/2:ℕ):ℝ)) := by
  have h₁ : 8*(n+j+m+2) ≤ N :=
    (Nat.mul_le_mul_right _ (by omega : 8 ≤ 8*K)).trans h
  have h₂ : 2*(K*(n+j+m+2)) ≤ N/4 := by
    rw [mul_assoc] at h
    omega
  have hw := width_pos L
  refine ⟨by omega,?_,?_,?_⟩
  · rw [show n+j+m+2 = n+j+1+m+1 by omega,add_mul (n+j+1+m) 1,add_mul (n+j+1) m,one_mul]
    omega
  · simpa only [mul_assoc] using Nat.mul_le_mul_right (width L) h₂
  have h₃ := Nat.mul_le_mul_right (width L) (show N/4+1 ≤ N/2 by omega)
  rw [add_mul,one_mul] at h₃
  have h₄ : L < width L := by unfold width; omega
  rw [mul_comm (width L:ℝ)]
  exact_mod_cast (show N/4*width L-1+L < N/2*width L by omega)

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Reference.Letters A}

set_option maxHeartbeats 1000000 in
theorem result (hν : IsFreeBoundaryState betaChi ν) (m : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ D : ℝ, 0 < D ∧
    ∀ {L : ℕ} {P : Sensor A 0 L} {q : Reference.Letters A} {κ δ : ℝ},
    Reported ν q P κ δ → ∀ {n j N : ℕ}, K*(n+j+m+2) ≤ N →
    ∀ (f : Word A n → ℝ), (∀ y, |f y| ≤ 1) → ∀ e : Site, ‖e‖ ≤ 1 →
    ∑ y, Reference.entries q (box (4*N)) y * |predict q N (stencil N e f m j) y|^2 ≤
      D * ((((n+j+m+2:ℕ):ℝ))/((N/4:ℕ):ℝ))^m := by
  obtain ⟨K,hK,D,hD,hd⟩ := measurable_jump hν m
  refine ⟨8*K,by omega,D*2^m,by positivity,?_⟩
  intro L P q κ δ h n j N hN f hf e he
  obtain ⟨h₀,h₁,h₂,h₃⟩ := scales hK hN L
  rw [pairing h he h₀]
  have ht := hd _ (width L) _ _ h₁ h₂ _ (axis_mem he (width L))
    (source P e f j) (response P (predict q N (stencil N e f m j))) (2^m)
    ((response_measurable P f).comp (continuous_shift _).measurable)
    (source_support he) (fun σ => response_le hf _)
    (response_measurable P _) (outside h₃ _) (response_le (predict_le (by positivity)
      (stencil_le hf)))
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (Nat.cast_pos.mpr (width_pos L)).ne'] at ht
  exact (le_abs_self _).trans (ht.trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Physical
end

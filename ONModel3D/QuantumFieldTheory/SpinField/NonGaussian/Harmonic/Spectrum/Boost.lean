module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Energy

/-! Transverse coordinates, their Euclidean rotations and the corresponding real boosts on the spectral variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum

open Filter MeasureTheory QFTInfra.Foundation NonzeroQFT Set
open Critical.Rotation (EnergyPoint Plane)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinatePacketTransverse coordinatePacketTransverse_at_normal coordinateFieldMirror
    packetEnergyFourierKernel packetEnergyFourier)
open Pair (Mode profile axisPoint)
open scoped Topology InnerProductSpace ENNReal
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t s d : ℝ} {b : Mode}

open Complex (I)
variable {G : Point 2 → ℝ} {σ : Measure EnergyPoint}
variable {i : Fin 2} {r : ℝ} {y : Plane}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinatePacketTransverse_apply)

def basis (i : Fin 2) : Plane := EuclideanSpace.single i 1

@[simp] theorem basis_self (i : Fin 2) : basis i i = 1 := by simp [basis]
@[simp] theorem basis_norm (i : Fin 2) : ‖basis i‖ = 1 := by simp [basis]
@[simp] theorem basis_left (i : Fin 2) (y : Plane) : inner ℝ (basis i) y = y i := by
  simp [basis,EuclideanSpace.inner_single_left]
@[simp] theorem basis_right (i : Fin 2) (y : Plane) : inner ℝ y (basis i) = y i := by
  rw [real_inner_comm,basis_left]

theorem shift_sq (i : Fin 2) (y : Plane) (a : ℝ) :
    ‖y + a • basis i‖^2 = ‖y‖^2 + 2*a*y i + a^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,basis_right,norm_smul,basis_norm,Real.norm_eq_abs,
    mul_one,sq_abs]
  ring

theorem place_sq (t : ℝ) (y : Plane) : Magnetic.length (place t y)^2 = t^2 + ‖y‖^2 := by
  rw [Magnetic.length_sq,place,coordinatePacketTransverse_apply,EuclideanSpace.norm_sq_eq]
  simp [Critical.Rotation.axis,Fin.sum_univ_succ,Fin.succAbove]

def turnTime (i : Fin 2) (r t : ℝ) (y : Plane) := t*Real.cos r + y i*Real.sin r

def turn (i : Fin 2) (r t : ℝ) (y : Plane) : Plane :=
  y + ((Real.cos r-1)*y i-t*Real.sin r) • basis i

theorem turn_length (i : Fin 2) (r t : ℝ) (y : Plane) :
    Magnetic.length (place (turnTime i r t y) (turn i r t y)) = Magnetic.length (place t y) := by
  apply (sq_eq_sq₀ (a := Magnetic.length (place (turnTime i r t y) (turn i r t y)))
    (b := Magnetic.length (place t y)) (norm_nonneg _) (norm_nonneg _)).mp
  rw [place_sq,place_sq,turn,shift_sq,turnTime]
  linear_combination (t^2+(y i)^2) * Real.sin_sq_add_cos_sq r

def boost (i : Fin 2) (r : ℝ) (q : EnergyPoint) : EnergyPoint :=
  (Real.cosh r*q.1 + Real.sinh r*q.2 i,
    q.2 + (Real.sinh r*q.1 + (Real.cosh r-1)*q.2 i) • basis i)

@[fun_prop] theorem continuous_boost (i : Fin 2) (r : ℝ) : Continuous (boost i r) := by
  unfold boost
  fun_prop

theorem invariant_sq (i : Fin 2) (r : ℝ) (q : EnergyPoint) :
    (boost i r q).1^2 - ‖(boost i r q).2‖^2 = q.1^2-‖q.2‖^2 := by
  simp only [boost,shift_sq]
  linear_combination (q.1^2-(q.2 i)^2) * Real.cosh_sq_sub_sinh_sq r

theorem cosh_gap (r : ℝ) : 0 < Real.cosh r - |Real.sinh r| := by
  refine sub_pos.mpr (abs_lt.mpr ⟨?_,Real.sinh_lt_cosh r⟩)
  have hh := Real.sinh_lt_cosh (-r)
  rw [Real.sinh_neg,Real.cosh_neg] at hh
  linarith

theorem energy_bound (i : Fin 2) (r : ℝ) {q : EnergyPoint} (hq : q ∈ coordinateSpectralCone) :
    (Real.cosh r - |Real.sinh r|)*q.1 ≤ (boost i r q).1 := by
  have hp := mul_le_mul_of_nonneg_left (hq i) (abs_nonneg (Real.sinh r))
  rw [← abs_mul] at hp
  simp only [boost]
  linarith [(neg_le_abs _).trans hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Ideal.Scaled
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Single.Norm

/-! Apply the weighted common-ratio estimate with the center deleted in each slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Mask

open MeasureTheory StatisticalMechanics Filter Critical NonGaussian Scaling Layer.Match
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open UniqueCFT.Report (Law)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {l : Filter ℕ} {D : ℕ → ℕ}
    {μ : FieldLaw 2} {A : Type} [Fintype A]
    {P Q : ∀ k, Sensor (A × Tag.Bits) 0 (D k)} {X Y : Fin 2 → Sphere.Row}

variable {I J : Type} [Fintype I] [Fintype J]
    (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) (m : ℕ) (z Δ : ℝ)


open Sphere (remainder)
open Normalize (Slot)

variable {ρ M ξ : ℝ}

theorem comparison [l.NeBot] (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) l (𝓝 μ))
    (hP : ∀ j, Sphere.Visit ν S l D (fun k => Tag.average (P k) j) (X j))
    (hp : ∀ k, Tag.Aligned (D k) (P k).read)
    (hQ : ∀ j, Sphere.Visit ν S l D (fun k => Tag.average (Q k) j) (Y j))
    (hq : ∀ k, Tag.Aligned (D k) (Q k).read)
    (hM : 0 < M) (hξ : 0 < ξ)
    (he : (ρ-1)^2 ≤ M * Sphere.Row.pair μ (remainder (X 0) (Y 0) 1)
      (remainder (X 0) (Y 0) 1))
    (hw : ∀ d : Slot (Option I × Fin 2) J,
      (∫ ω, (∑ i ∈ box m, Mask.coefficient m (Tag.menu ψ f) g d i *
        (z * ((remainder (X 0) (Y 0) ρ).translate Δ (embed i)).apply ω))^2 ∂μ.toMeasure) ≤
      ξ * Sphere.Row.pair μ (remainder (X 0) (Y 0) 1) (remainder (X 0) (Y 0) 1))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in l,
      let E := ∫ σ, ((P k).distance (Q k) 0 σ)^2 ∂ν.toMeasure
      (ρ-1)^2 ≤ M * (E + η) ∧
        (∫ σ, ‖Mask.vector ψ f g m z (P k) 0 σ -
          ρ • Mask.vector ψ f g m z (Q k) 0 σ‖^2 ∂ν.toMeasure) ≤
          Fintype.card (Slot (Option I × Fin 2) J) * (ξ * (E + η)) := by
  let Z := remainder (X 0) (Y 0) 1
  let C := Sphere.Row.pair μ Z Z
  let V (k : ℕ) (σ : Ω) :=
    Mask.vector ψ f g m z (P k) 0 σ - ρ • Mask.vector ψ f g m z (Q k) 0 σ
  let w := Mask.coefficient m (Tag.menu ψ f) g
  have h₀ := Ideal.mean hν hS hl hP hp hQ hq 0
  have hh : ∀ᶠ k in l, C - η / 2 ≤
      ∫ σ, ((P k).distance (Q k) 0 σ)^2 ∂ν.toMeasure := by
    have ht : C = ∫ ω, ((X 0).apply ω - (Y 0).apply ω)^2 ∂μ.toMeasure := by
      simp only [C,Z,Sphere.Row.pair_self,Sphere.remainder_apply,one_mul]
    rw [ht]
    exact (h₀.eventually_const_lt (sub_lt_self _ (half_pos hη))).mono
      fun k hk => hk.le.trans (Ideal.cost ν (P k) (Q k) _)
  have ht : ∀ᶠ k in l, ∀ d, (∫ σ, (V k σ d)^2 ∂ν.toMeasure) ≤ ξ * (C + η/2) := by
    refine eventually_all.mpr fun d => ?_
    have h := Ideal.scaled m z Δ hν hS hl hP hp hQ hq (w d) ρ (Stair.color J Prod.snd d)
    have hz (n : ℕ) : center 0 n 0 = 0 := by simp only [center,smul_zero,zero_add]
    simp only [V,Mask.vector,Noise.average,hz,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact (h.eventually_lt_const ((hw d).trans_lt
      (mul_lt_mul_of_pos_left (lt_add_of_pos_right C (half_pos hη)) hξ))).mono fun _ hk => hk.le
  filter_upwards [hh,ht] with k hk hk'
  have hb : C + η/2 ≤ (∫ σ, ((P k).distance (Q k) 0 σ)^2 ∂ν.toMeasure) + η :=
    by linarith only [hk]
  refine ⟨he.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (half_pos hη).le).trans hb) hM.le),?_⟩
  have hv : Continuous (V k) :=
    (Noise.average_continuous (hp k).vector.continuous 0 (D k) m z w (Stair.color J Prod.snd) 0).sub
      ((continuous_const (y := ρ)).smul
        (Noise.average_continuous (hq k).vector.continuous 0 (D k) m z w (Stair.color J Prod.snd) 0))
  exact (Stair.Single.integral_le (π := ν) hv hk').trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hξ.le) (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Mask
end

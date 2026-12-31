module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Transport
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Mesh
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Ball
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Nested
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Bubble

/-! At every fixed fraction of the peak scale the normalized prediction
has all prescribed high moments. The large initial moment is paid by
the diverging height of the peak, so its bound can depend on the order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant

open Filter PhaseDiagram Synchronous Projection QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal
open Heated.Rigid.Truncate (high)
open Heated.Rigid.Ground (high_smul)
open Planar.Stress.Fixed.Construction.Displacement.Report.White (floor_geometry)
open scoped Topology

variable {s n : ℕ → ℕ} {X : ℕ → Reading} {β ρ : ℝ} {ν : State}

def Initial (β : ℝ) (s : ℕ → ℕ) (X : ℕ → Reading) : Prop :=
  ∀ p : ℕ, 128 ≤ p → ∃ C : ℝ, ∀ᶠ i in atTop, high β p (X i) (s i) ≤ C

private theorem sizes (s n : ℕ → ℕ) (i : ℕ) {J : ℕ} (hJ : 4 ≤ J)
    (hi : J ≤ mesh s n i) :
    ((mesh s n i / J : ℕ) : ℝ) ≤ (2:ℝ)^(n i)*s i ∧
    (2:ℝ)^(n i)*s i ≤ (2 * J : ℝ) * ((mesh s n i / J : ℕ) : ℝ) := by
  have h := (floor_geometry (by omega : 2 ≤ J) hi).2.2.2
  have he : mesh s n i = 4 * (2^(n i)*s i) := mul_assoc ..
  have h₁ : mesh s n i / J ≤ 2^(n i)*s i := by
    apply Nat.div_le_of_le_mul
    rw [he]
    exact Nat.mul_le_mul_right _ hJ
  have h₂ : 2^(n i)*s i ≤ 2*J*(mesh s n i/J) :=
    le_trans (he.ge.trans' (Nat.le_mul_of_pos_left _ (by decide : (0:ℕ) < 4))) h
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

private theorem rescale {W T A D C K : ℝ} (hW : 0 < W) (hT : 0 ≤ T)
    (hD : 0 < D) (hC : 0 < C) (hK : 0 < K) (hρ : 0 ≤ ρ)
    (hs : T ≤ K*W) (hh : W^ρ * A ≤ C * (T^ρ * D)) :
    |D⁻¹| * A ≤ C * K^ρ := by
  have ht := Real.rpow_le_rpow hT hs hρ
  rw [Real.mul_rpow hK.le hW.le] at ht
  rw [abs_of_pos (inv_pos.mpr hD), inv_mul_le_iff₀ hD]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hW ρ)
  exact hh.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hD.le)
    hC.le).trans_eq (by ring))

theorem Predictable.of_peak (hν : Detect.Row β ν)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 95/32) (hs : Tendsto s atTop atTop)
    (hx : ∀ᶠ i in atTop, DependsOn (X i) (box (s i) : Set Site))
    (hi : Initial β s X)
    (hp : Orbit.Peak (dyadic ν s X) ((2:ℝ)^ρ) n) :
    Predictable β (mesh s n) (fun i => (dyadic ν s X i (n i))⁻¹ • X i) := by
  intro p hP
  obtain ⟨s₀,C,hC,hc⟩ := Transfer.dyadic p p hP (by omega) le_rfl hρ hρ'
  obtain ⟨M,hM⟩ := hi p hP
  filter_upwards [eventually_ge_atTop 4] with J hJ
  refine ⟨C * (2*J:ℝ)^ρ,?_⟩
  have hj : 1 ≤ J := by omega
  filter_upwards [hx, hs.eventually_ge_atTop s₀, hs.eventually_ge_atTop 1,
    (mesh_late hs n).eventually_ge_atTop J, mesh_small s hp.scale J,
    hp.pos, hp.height.eventually_ge_atTop M, hM] with i hx' h₀ h₁ h₂ h₃ h₄ h₅ h₆
  have hle : s i ≤ mesh s n i / J := (Nat.le_div_iff_mul_le hj).mpr
    ((mul_comm _ _).trans_le h₃)
  obtain ⟨hs₁,hs₂⟩ := sizes s n i hJ h₂
  have hstart : (s i:ℝ)^ρ * high β p (X i) (s i) ≤
      ((2:ℝ)^(n i)*s i)^ρ * dyadic ν s X i (n i) := by
    unfold dyadic
    rw [dyadic_height]
    exact mul_le_mul_of_nonneg_left (h₆.trans h₅) (by positivity)
  have hdy (j : ℕ) (_ : j ≤ n i) :
      ((2:ℝ)^j*s i)^ρ * D ν (X i) ((2:ℝ)^j*s i) ≤
        ((2:ℝ)^(n i)*s i)^ρ * dyadic ν s X i (n i) := by
    unfold dyadic
    rw [dyadic_height,dyadic_height]
    exact mul_le_mul_of_nonneg_left (hp.maximum i j) (by positivity)
  have hu := hc hν h₀ h₁ hle hs₁ (mul_nonneg (by positivity) h₄.le) hx' hstart hdy
  change high β p ((dyadic ν s X i (n i))⁻¹ • (X i : Planar.Stress.Fixed.Observable)) _ ≤ _
  rw [high_smul _ _ (by omega : 0 < p)]
  exact rescale (Nat.cast_pos.mpr (h₁.trans hle)) (by positivity) h₄ hC
    (by positivity) hρ hs₂ hu

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant
end

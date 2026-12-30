module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Transport

/-! A mirror estimate at any strictly larger exponent annihilates
a sequence of local tests in the growing norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open NonGaussian (betaChi)
open Detect (Row gibbsAverage freeCube prediction)
open Truncate (Strong high high_pow high_nonneg)
open Heated.Insertion (Base centered centered_bound centered_depends centered_continuous)
open scoped Topology

open Stress.Fixed.Shell (mirror)

variable {u : ℕ → ℕ} {β : ℕ → ℝ} {μ : ℕ → Collision.State}
    {X : ℕ → Observable} {l : ℕ → Observable → ℝ} {γ d a : ℝ}


theorem Power.vanish (hl : Power u β l γ) (m : Level u β μ) (hX : Initial u β X)
    (hγ : γ ≤ 95/32) (hd : 0 ≤ d) (hγd : γ < d) (hm : Decay u μ X d) :
    Tendsto (fun i => l i (X i)) atTop (𝓝 0) := by
  obtain ⟨a,ha,K,hK,A,hA,h⟩ := m.transport hX hγ hd hγd hm
  obtain ⟨C,hC,hc⟩ := hl
  obtain ⟨_,_,hx⟩ := hX.localize
  have hK' : (1:ℝ) < K := Nat.one_lt_cast.mpr (by omega)
  have ht : Tendsto (fun j : ℕ => ((K^j*4:ℕ):ℝ)) atTop atTop := by
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact (tendsto_pow_atTop_atTop_of_one_lt hK').atTop_mul_const (by norm_num)
  have hv := ((tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp ht).const_mul (C*A)
  rw [mul_zero] at hv
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨j,hj⟩ := (hv.eventually_lt_const hε).exists
  let k := K^j*4
  have hk : 4 ≤ k := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  change C*A*(k:ℝ)^(-(a-γ)) < ε at hj
  filter_upwards [h j,hc k (by omega),hx] with i hi h₁ h₂
  have hs : 2*u i ≤ k*u i := Nat.mul_le_mul_right _ (by omega)
  rw [Real.dist_eq,sub_zero]
  refine (h₁ _ (hX.cont i) (h₂.1.mono (Finset.coe_subset.mpr (Cut.box_subset hs)))).trans_lt
    (lt_of_le_of_lt ?_ hj)
  have he : (k:ℝ)^γ = (k:ℝ)^(-(a-γ)) * (k:ℝ)^a := by
    rw [← Real.rpow_add hk',show -(a-γ)+a=γ by ring]
  rw [he]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ C*(k:ℝ)^(-(a-γ))) |>.trans_eq (by ring))

theorem Power.coarsen (hl : Power u β l γ) (hγ : γ ≤ d) : Power u β l d := by
  obtain ⟨A,hA,ha⟩ := hl
  refine ⟨A,hA,fun k hk => ?_⟩
  have he : (k:ℝ)^γ ≤ (k:ℝ)^d := Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr (by omega)) hγ
  filter_upwards [ha k hk] with i hi X hX hs
  exact (hi X hX hs).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hA.le)
    (high_nonneg ..))

theorem Power.growth (hl : Power u β l γ) (hγ : γ ≤ 95/32)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} (m : Horizon.Scale ν S hS p Q) (hu : u = m.u) (hb : β = m.β)
    (hr : ∀ᶠ i in atTop, Reader (m.β i) (2*m.u i) (l i)) : m.Growth 128 l := by
  subst u β
  refine ⟨by decide,hr,?_⟩
  simpa only [Power,Real.rpow_ofNat] using hl.coarsen (by linarith only [hγ] : γ ≤ 6)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground
end

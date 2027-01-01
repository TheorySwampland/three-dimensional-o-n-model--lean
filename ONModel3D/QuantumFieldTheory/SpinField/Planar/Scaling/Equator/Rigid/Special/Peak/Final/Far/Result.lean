module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Give the physical off-diagonal covariance estimate with integrable exponent independent of the moving frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Filter Set Stress.Fixed
open Peak Peak.Curvature
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
variable (s : Scene hν hS hp)

open Source
open Equator.Quiet.Profile.Insertion (Rate)
open Tail.Scale (order)
open Tail.Sampling (factor)
open Source.Expansion (Schedule)

variable {r : Rates} {T : Rate ν} {δ ε γ B B₀ C D J b : ℝ} {n : ℕ}
    {S₀ : Schedule ν B}

set_option maxHeartbeats 1200000 in
theorem physical : General s := by
  obtain ⟨T⟩ := Equator.Quiet.Profile.Insertion.rate hν
  obtain ⟨p₁,hp₁,D₁,_,J₁,_,ho⟩ := Tail.outer hν
  let ε := min (1/10000) ((p₁-1)/30)
  have he : ε ∈ Ioc (0:ℝ) (1/1000) :=
    ⟨lt_min (by norm_num) (div_pos (sub_pos.mpr hp₁.1) (by norm_num)),
      (min_le_left ..).trans (by norm_num)⟩
  have hp' : 1+30*ε ≤ p₁ := by
    unfold ε
    linarith only [min_le_right (1/10000) ((p₁-1)/30)]
  obtain ⟨B,C,D,hc⟩ := control hν
  obtain ⟨H,hH,η,hη,N,hN⟩ := s.coefficients (div_pos he.1 (by norm_num : (0:ℝ)<8))
  obtain ⟨S₀,n,hs,hD,hb⟩ := Tail.Scale.select hν T s.initial.g.cost_pos.le he hp' ho
    (show 1 ≤ B^2+1 by linarith only [sq_nonneg B]) one_pos le_rfl H
  have hw : Weights S₀ n (Tail.Scale.radius T 1) (order T) ε J₁ B C D := by
    refine ⟨hb,hc,?_,hD.symm ▸ hH.le⟩
    unfold ε
    linarith only [min_le_left (1/10000) ((p₁-1)/30)]
  refine ⟨allowance T,allowance_mem T,1,le_rfl,fun r hr =>
    ⟨4000,by norm_num,1/8,by norm_num,?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  obtain ⟨η',hη',N',hN'⟩ := selection s hr hs hw hγ
  refine ⟨max N N',min η η',lt_min hη hη',?_⟩
  intro z hz hn hv M F w t ht σ hσ y h₁ h₂ x hx
  have hi := hN z hz ((le_max_left ..).trans hn) (hv.trans (min_le_left ..)) r
  have hj := hN' z hz ((le_max_right ..).trans hn) (hv.trans (min_le_right ..))
  have hh : ReferenceBound F M (s.size z) ε S₀.D := by rw [hD]; exact hi
  rw [mul_assoc (4000:ℝ)] at h₁ ⊢
  exact hj hh t ht σ hσ y h₁ h₂ x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end

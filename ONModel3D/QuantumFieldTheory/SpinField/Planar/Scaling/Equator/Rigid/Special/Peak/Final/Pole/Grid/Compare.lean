module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Order
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Energy
import Mathlib.Tactic.Linarith

/-! Dominate the signed change of the spin by the positive transverse kernel at zero field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid

open Critical NonGaussian StatisticalMechanics Filter MeasureTheory Real Set
open Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Equator.Quiet.Profile
open Equator.Quiet.Sphere
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a b c : Site → ℝ} {Λ Ω : Finset Site} {i j : Site} {t B C L : ℝ}

open Probe.Box (pair axial)
open Critical (slidingConstant)
open NonGaussian.Threshold (twoPoint_nonneg)

theorem single_pair (hν : IsFreeBoundaryState betaChi ν) (h₀ : (0:Site) ∈ Λ)
    (hc : 0 ≤ c) :
    pair 0 (atSite Λ 0) (restrict Λ c) ≤ ∑ i ∈ Λ, c i * twoPoint ν i := by
  let o : ↥Λ := ⟨0,h₀⟩
  rw [Probe.Box.pair_eq,atSite_eq h₀,← Finset.sum_coe_sort Λ (fun i => c i * twoPoint ν i)]
  rw [Finset.sum_eq_single o]
  · rw [show (⟨0,h₀⟩ : ↥Λ) = o from rfl]
    simp only [Pi.single_eq_same,one_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hh := kernel_le hν o o j
    rw [show o.val = 0 from rfl,sub_zero] at hh
    exact mul_le_mul_of_nonneg_left hh (hc j.val)
  · intro i _ hi
    rw [show (⟨0,h₀⟩ : ↥Λ) = o from rfl]
    simp only [Pi.single_eq_of_ne hi,zero_mul,Finset.sum_const_zero]
  simp

theorem one_way (hν : IsFreeBoundaryState betaChi ν) (h₀ : (0:Site) ∈ Λ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : a ≤ b+c) :
    axial (restrict Λ a) (atSite Λ 0) - axial (restrict Λ b) (atSite Λ 0) ≤
      ∑ i ∈ Λ, c i * twoPoint ν i := by
  have hu : axial (restrict Λ a) (atSite Λ 0) ≤
      axial (restrict Λ b + restrict Λ c) (atSite Λ 0) :=
    Probe.Box.axial_mono (fun i => ha i.val) (fun i => he i.val) (atSite_pos Λ 0)
  have hk := Probe.Box.response (show 0 ≤ restrict Λ b from fun i => hb i.val)
    (show 0 ≤ restrict Λ c from fun i => hc i.val) (atSite_pos Λ 0)
  exact (sub_le_sub hu le_rfl).trans (hk.2.1.trans (hk.2.2.trans (single_pair hν h₀ hc)))

theorem two_way (hν : IsFreeBoundaryState betaChi ν) (h₀ : (0:Site) ∈ Λ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ∀ i, |a i-b i| ≤ c i) :
    |axial (restrict Λ a) (atSite Λ 0) - axial (restrict Λ b) (atSite Λ 0)| ≤
      ∑ i ∈ Λ, c i * twoPoint ν i := by
  have hp : 0 ≤ c := fun i => (abs_nonneg _).trans (hc i)
  rw [abs_le,neg_le,neg_sub]
  exact ⟨one_way hν h₀ hb ha hp (fun i => by
    rw [Pi.add_apply]; linarith only [(abs_le.mp (hc i)).1]),
    one_way hν h₀ ha hb hp (fun i => by
      rw [Pi.add_apply]; linarith only [(abs_le.mp (hc i)).2])⟩

theorem summed (hν : IsFreeBoundaryState betaChi ν) {N : ℕ} (hN : 0 < N)
    (ha : Local a) (hb : Local b) (h₁ : 0 ≤ a) (h₂ : 0 ≤ b) (hB : 0 ≤ B)
    (hd : ∀ i, |a i - b i| ≤ B*decay N i) :
    |reading ν a 0 - reading ν b 0| ≤ B * (16 * (slidingConstant * boxSum ν N)) := by
  apply le_of_tendsto ((limit hν ha 0).sub (limit hν hb 0)).abs
  filter_upwards [eventually_ge_atTop {(0:Site)}] with Λ hΛ
  refine (two_way (c := fun i => B*decay N i) hν (hΛ (Finset.mem_singleton_self _))
    h₁ h₂ hd).trans ?_
  simp only [mul_assoc B,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (rows hν hN _) hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end

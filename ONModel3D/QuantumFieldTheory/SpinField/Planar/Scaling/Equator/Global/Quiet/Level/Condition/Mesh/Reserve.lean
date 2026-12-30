module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Stock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every fixed multiple of the field length sees the same conformal
limit. A fixed large starting multiple therefore suffices for any
number of shells, with a uniform ceiling on the positive field. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh

open Critical Critical.Interaction Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh)
open Thermal.Reheat (distance distance_limit distance_top)
open Sphere.Barrier.Shell (Stock loss)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ ε α : ℝ} {a : ℕ → Spacing}

theorem reserve (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hs : Scales Q Δ) (hc : Conformal (Magnetic.kernel Q) Δ) (c : Spacing) (hα : 0 < α)
    (hε : 0 < ε) :
    let z := Collision.adjust c (probeUnit ν S p)
    ∃ (q : ℕ) (K : ℝ), 2 ≤ q ∧ ∀ M : ℝ, 0 < M → ∀ n : ℕ, ∀ᶠ j in atTop,
      ∀ V : Finset Site, ∀ᶠ Λ : Finset Site in atTop, ∀ x ∈ V,
      Stock ν K (1+ε) (α*M^(3-Δ)*dose z (a j)) (move (-x) Λ) (q*distance (a j) M⁻¹) n := by
  intro z
  have hP : Q ∈ Rigid.Special.primaryLaws ν S p := ⟨⟨a,ha,hl⟩,Δ,hs,hc⟩
  obtain ⟨K,hK,O,ho,hO,R₀,hg⟩ := Profile.pressure hν hS hp
    (Set.singleton_subset_iff.mpr hP) isCompact_singleton hε
  have hQ : Q ∈ O := hO (Set.mem_singleton _)
  obtain ⟨L,_,hL,_,hu⟩ := units hν hS hp ha hl hs c
  obtain ⟨q,hq⟩ := exists_nat_ge (max 2 (K/(α*L)))
  have hq₂ : 2 ≤ q := by exact_mod_cast (le_max_left ..).trans hq
  have hq' : K ≤ q*(α*L) := (div_le_iff₀ (by positivity)).mp ((le_max_right ..).trans hq)
  refine ⟨q,K,hq₂,fun M hM n => ?_⟩
  let m := fun j => distance (a j) M⁻¹
  have hm : Tendsto m atTop atTop := distance_top ha (inv_pos.mpr hM)
  have hr := distance_limit ha (inv_pos.mpr hM)
  refine stock (m := m) (δ := fun j => α*M^(3-Δ)*dose z (a j)) hν (by omega) hK hm ?_ ?_ n
  · filter_upwards [hu hm (inv_pos.mpr hM) hr,hm.eventually_gt_atTop 0] with j hj hj'
    have h₁ := hj.1
    rw [Real.inv_rpow hM.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at h₁
    rw [← div_eq_mul_inv,div_le_iff₀ (Report.unit_pos hν hj')]
    exact hq'.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hα.le)
      (Nat.cast_nonneg q)).trans_eq (by dsimp only [m,z]; ring))
  intro r hr'
  have hpos : 0 < r := by omega
  have ht : Tendsto (fun j => r*m j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ hpos) hm
  have hu' : Tendsto (fun j => (a j).val * (r*m j:ℕ)) atTop (𝓝 ((r:ℝ)*M⁻¹)) :=
    (hr.const_mul (r:ℝ)).congr fun j => by rw [Nat.cast_mul]; unfold m; ring
  have hf := (along hν hS hp ha hl hs c ht (by positivity) hu').1
  filter_upwards [ht.eventually_ge_atTop R₀,hf.eventually (ho.mem_nhds hQ)] with j hj hj'
  exact hg _ hj hj'

theorem shells (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hs : Scales Q Δ) (hc : Conformal (Magnetic.kernel Q) Δ) (c : Spacing) (hα : 0 < α)
    (d : ℕ) :
    let z := Collision.adjust c (probeUnit ν S p)
    ∀ᶠ L : ℝ in atTop, ∀ M : ℝ, 0 < M → ∃ (q n : ℕ) (K k : ℝ), 2 ≤ q ∧ 1 < k ∧
      ((1024^n*q:ℕ):ℝ) ≤ L ∧ loss k ^ n ≤ (1/L^d)^2 ∧ ∀ᶠ j in atTop,
      ∀ V : Finset Site, ∀ᶠ Λ : Finset Site in atTop, ∀ x ∈ V,
      Stock ν K k (α*M^(3-Δ)*dose z (a j)) (move (-x) Λ) (q*distance (a j) M⁻¹) n := by
  intro z
  obtain ⟨ε,hε,h⟩ := Sphere.Barrier.Power.choose (d+1)
  obtain ⟨q,K,hq,hg⟩ := reserve hν hS hp ha hl hs hc c hα hε
  obtain ⟨A,hA,ha'⟩ := h q hq
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop (q:ℝ)] with L hL hq' M hM
  obtain ⟨n,hn,he⟩ := ha' L hq'
  have hp : 0 < L := hA.trans_le hL
  refine ⟨q,n,K,1+ε,hq,lt_add_of_pos_right _ hε,hn,he.trans
    (pow_le_pow_left₀ (by positivity) ?_ 2),hg M hM n⟩
  rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (L^d)]
  exact mul_le_mul_of_nonneg_right hL (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh
end

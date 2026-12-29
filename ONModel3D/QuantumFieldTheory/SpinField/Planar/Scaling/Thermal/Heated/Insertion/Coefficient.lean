module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Convergence
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Tail
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Restrict
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Coefficients of the corrected words with fixed bonds. On two meshes
with the same critical magnetic law they converge to one limit along all
moving bonds and magnetic sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition hiding block
open Exterior hiding insertion truncate
open Exterior.Coefficient (kernel)
open Exterior.Forest (Spaced Pinned pinnedSites)
open Dose.Cumulant (mean corrected corrected_map block truncate)
open Dose.Forest (thermal continuous_thermal mass exponent gain)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i}
    {k n q M : ℕ} {X : Config 2 (k+k)} {Y : Config 2 n} {d : Fin n → Fin 3}

section Limit

variable (hν : IsFreeBoundaryState betaChi ν) (hs : StrictMono u) (ht : StrictMono v)
    (hj : Joint ν hS p u hu v hv) (he : Prepared ν hS p u hu v hv) (hm : Spins ν hS p u hu v hv)

include hν hs ht hj he hm

private theorem vacuum_common (hY : Function.Injective Y) (hb : ∀ i, ‖Y i‖ ≠ (M:ℝ)+1)
    (X : Config 2 (k+k)) (d : Fin n → Fin 3) (s : Finset (Fin n)) :
    Common u hu v hv X Y d (fun R _ _ x =>
      mean ν (fun σ => ∏ i ∈ s, thermal ν (Unit.T ν) (M+1) R (x i) σ)) := by
  let X₀ : Config 2 (0+0) := fun i => Fin.elim0 i
  obtain ⟨c,h₁,h₂⟩ := subword (M := M) hν hs ht hj he hm (X := X₀) (fun {i} => Fin.elim0 i)
    hY (fun _ l => Fin.elim0 l) hb d s
  have h (R : ℕ) (hR : 0 < R) (σ : SpinConfiguration 2) :
      Exterior.insertion ν S p R hR X₀ σ = 1 := by
    simp [Exterior.insertion,gridWord,signal,StatisticalMechanics.PhaseDiagram.XY.re]
  refine ⟨c,fun x _ hx _ => (h₁ x (fun _ => X₀) hx tendsto_const_nhds).congr fun i => ?_,
    fun x _ hx _ => (h₂ x (fun _ => X₀) hx tendsto_const_nhds).congr fun i => ?_⟩ <;>
  · simp only [h,mul_one]
    rfl

private theorem block_common (hY : Function.Injective Y) (hb : ∀ i, ‖Y i‖ ≠ (M:ℝ)+1)
    (X : Config 2 (k+k)) (d : Fin n → Fin 3) (B : Finset (Fin n)) :
    Common u hu v hv X Y d (fun R _ _ x => block ν (Unit.T ν) (M+1) R x B) := by
  unfold block cumul loga
  refine Common.sum Finset.univ fun π => (Common.const _).mul ?_
  exact Common.prod π.parts (vacuum_common hν hs ht hj he hm hY hb X d)

private theorem factor_common (hY : Function.Injective Y) (hb : ∀ i, ‖Y i‖ ≠ (M:ℝ)+1)
    (X : Config 2 (k+k)) (d : Fin n → Fin 3) (B : Finset (Fin n)) :
    Common u hu v hv X Y d (fun R _ _ x =>
      expo (-truncate 12 (block ν (Unit.T ν) (M+1) R x)) B) := by
  unfold expo
  refine Common.sum Finset.univ fun π => Common.prod π.parts fun A => ?_
  simp only [Series.neg_apply,truncate,Series.cut]
  by_cases ha : A.card ≤ 12
  · simp only [ite_eq_left ha]
    exact (block_common hν hs ht hj he hm hY hb X d A).neg
  simp only [ite_eq_right ha]
  exact Common.const _

omit hν hs ht hj he hm in
private theorem expand (ν : State) (S : LatticeFamily) (p : RealTest) (M R : ℕ)
    (hr : 0 < R) (X : Config 2 (k+k)) (x : Fin n → LatticeBond) :
    kernel ν S p M R hr X x = ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
      (∫ σ, (∏ i ∈ s, thermal ν (Unit.T ν) (M+1) R (x i) σ) *
        Exterior.insertion ν S p R hr X σ ∂ν.toMeasure) *
        expo (-truncate 12 (block ν (Unit.T ν) (M+1) R x)) (Finset.univ \ s) := by
  unfold kernel corrected wick
  simp only [Series.mul_apply,power,Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp_rw [mul_right_comm _ (expo _ _)]
    exact integral_mul_const _ _
  intro s _
  refine (Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _))
  exact ((continuous_finsetProd _ fun _ _ => continuous_thermal _ _ _ _ _).mul
    continuous_const).mul (continuous_insertion ν S p R hr X)

theorem kernel_common (hi : Function.Injective X) (hY : Function.Injective Y)
    (hc : ∀ i l, Y i ≠ X l) (hb : ∀ i, ‖Y i‖ ≠ (M:ℝ)+1) (d : Fin n → Fin 3) :
    Common u hu v hv X Y d (fun R hr w x => kernel ν S p M R hr w x) := by
  simp_rw [expand]
  exact Common.sum _ fun s => (subword hν hs ht hj he hm hi hY hc hb d s).mul
    (factor_common hν hs ht hj he hm hY hb X d _)

end Limit

theorem pinned_kernel (ν : State) (S : LatticeFamily) (p : RealTest) (M R : ℕ) (hR : 0 < R)
    (w : Config 2 (k+k)) (z : Fin q → LatticeBond) (x : Fin n → LatticeBond) :
    pinned ν (Unit.T ν) (M+1) R 12 z (Exterior.insertion ν S p R hR w) x =
      kernel ν S p M R hR w (Fin.append x z) := by
  unfold pinned kernel
  refine integral_congr_ae (.of_forall fun σ => congrArg (· * _) ?_)
  have h := corrected_map ν (Unit.T ν) (M+1) R 12 (Fin.append x z) Finset.univ
    finSumFinEquiv.toEmbedding σ
  rw [Finset.map_univ_equiv] at h
  rw [h]
  congr 1
  funext i
  rcases i with i | i
  · exact (Fin.append_left x z i).symm
  exact (Fin.append_right x z i).symm

/-- Fixed labels near distinct points of the unit cube are spaced. -/
theorem spaced_moving {m : ℕ} (hu : ∀ i, 0 < u i) {W : Config 2 m} (hW : Function.Injective W)
    (hb : ∀ i, ‖W i‖ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ y : ℕ → Fin m → LatticeBond,
      Tendsto (fun i j => Stress.position (reciprocal (u i) (hu i)) (y i j).1) atTop (𝓝 W) →
      ∀ᶠ i in atTop, Spaced (u i) δ (y i) := by
  have hp : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → δ < ‖W i - W j‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ h => (h hij).elim
    exact ((eventually_lt_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr (hW.ne hij)))).filter_mono
      nhdsWithin_le_nhds).mono fun _ h _ => h
  obtain ⟨δ,h₃,h₁,h₂⟩ := (hp.and (eventually_mem_set.mpr
    (Ioc_mem_nhdsGT (zero_lt_one' ℝ)))).exists
  refine ⟨δ,h₁,h₂,fun y hy => ?_⟩
  have hin : ∀ᶠ i in atTop, ∀ j,
      ‖Stress.position (reciprocal (u i) (hu i)) (y i j).1‖ < 1 :=
    eventually_all.mpr fun j => (tendsto_pi_nhds.mp hy j).norm.eventually_lt_const (hb j)
  have hgap : ∀ᶠ i in atTop, ∀ j l, j ≠ l → δ <
      ‖Stress.position (reciprocal (u i) (hu i)) (y i j).1 -
        Stress.position (reciprocal (u i) (hu i)) (y i l).1‖ := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
    by_cases hjl : j = l
    · exact .of_forall fun _ h => (h hjl).elim
    exact (((tendsto_pi_nhds.mp hy j).sub (tendsto_pi_nhds.mp hy l)).norm.eventually_const_lt
      (h₃ j l hjl)).mono fun _ h _ => h
  filter_upwards [hin,hgap] with i hi hg
  have hr : (0:ℝ) < u i := Nat.cast_pos.mpr (hu i)
  have hn (x : Site) : ‖Stress.position (reciprocal (u i) (hu i)) x‖ = (u i : ℝ)⁻¹ * ‖x‖ := by
    have h := norm_sample_site (reciprocal (u i) (hu i)) x
    exact h
  refine ⟨fun j => ?_,fun j l hjl => ?_⟩
  · have h := (hi j).le
    rw [hn,inv_mul_le_iff₀ hr,mul_one] at h
    exact mem_box_norm.mpr h
  have h := (hg j l hjl).le
  have hd : Stress.position (reciprocal (u i) (hu i)) (y i j).1 -
      Stress.position (reciprocal (u i) (hu i)) (y i l).1 =
        Stress.position (reciprocal (u i) (hu i)) ((y i j).1 - (y i l).1) := by
    funext a
    simp only [Stress.position,Pi.sub_apply,Int.cast_sub,mul_sub]
  rw [hd,hn,le_inv_mul_iff₀ hr,mul_comm] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
end

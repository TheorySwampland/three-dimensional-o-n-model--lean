module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Box.Limit

/-! Pass each fixed finite-source, single-spin reading through arbitrary free boxes. -/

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

open NonGaussian.Threshold (betaChi_pos free_at_chi)
open StatisticalMechanics.PhaseDiagram
open Probe.Box (axial quotient)

def restrict (Λ : Finset Site) (a : Site → ℝ) (i : ↥Λ) := a i.val

def atSite (Λ : Finset Site) (i : Site) (j : ↥Λ) : ℝ := if i = j.val then 1 else 0

theorem atSite_pos (Λ : Finset Site) (i : Site) : 0 ≤ atSite Λ i := by
  intro j
  simp only [atSite,Pi.zero_apply]
  split <;> norm_num

theorem sample (h : ∀ i ∉ Λ, a i = 0) (η : Pattern 2 Λ) :
    field a (fillRegion Λ XY.aligned η) = LeeYang.projection (restrict Λ a) 0 η := by
  rw [field_eq h,← Finset.sum_coe_sort,LeeYang.projection]
  exact Finset.sum_congr rfl fun j _ => by
    rw [show fillRegion Λ XY.aligned η j.val = η j from dite_eq_left j.property]
    rfl

theorem spin_eq (hi : i ∈ Λ) (η : Pattern 2 Λ) :
    spin i (fillRegion Λ XY.aligned η) = LeeYang.projection (atSite Λ i) 0 η := by
  let j : ↥Λ := ⟨i,hi⟩
  have he : atSite Λ i = Pi.single j 1 := by
    funext k
    simp [atSite,Pi.single_apply,j,Subtype.ext_iff,eq_comm]
  rw [he,spin,show fillRegion Λ XY.aligned η i = η j from dite_eq_left hi]
  simp [LeeYang.projection,Pi.single_apply,ite_mul]

theorem finite (hi : i ∈ Λ) (ha : ∀ i ∉ Λ, a i = 0) :
    reading (XY.freeLaw betaChi Λ) a i = axial (restrict Λ a) (atSite Λ i) := by
  have hc := (show Local a from ⟨Λ,ha⟩).continuous
  have ht : Continuous (tilt a) := hc.rexp
  have hn : Continuous (fun σ => spin i σ * tilt a σ) := (continuous_spin_at i).mul ht
  rw [reading,Pressure.tilted]
  have he (f : Observable) (hf : Continuous f) :
      (∫ σ, f σ ∂(XY.freeLaw betaChi Λ).toMeasure) =
        finiteExpectation betaChi Λ 0 (fun η => f (fillRegion Λ XY.aligned η)) :=
    integral_volumeLaw betaChi Λ 0 XY.aligned ⟨_,hf⟩
  rw [he _ hn,he _ ht]
  simp only [tilt,sample ha,spin_eq hi]
  exact Probe.Box.quotient ..

theorem limit (hν : IsFreeBoundaryState betaChi ν) (ha : Local a) (i : Site) :
    Tendsto (fun Λ : Finset Site => axial (restrict Λ a) (atSite Λ i)) atTop
      (𝓝 (reading ν a i)) := by
  have hl : Tendsto (XY.freeLaw betaChi) atTop (𝓝 ν) := by
    rw [StatisticalMechanics.free_unique hν free_at_chi]
    exact XY.tendsto_freeLaw betaChi_pos.le (Ω := id) fun Λ => eventually_ge_atTop Λ
  have h (f : Observable) (hf : Continuous f) :
      Tendsto (fun Λ => ∫ σ, f σ ∂(XY.freeLaw betaChi Λ).toMeasure) atTop
        (𝓝 (∫ σ, f σ ∂ν.toMeasure)) :=
    (ProbabilityMeasure.continuous_integral_continuousMap (⟨_,hf⟩ : C(SpinConfiguration 2,ℝ))).continuousAt.tendsto.comp hl
  have ht : Continuous (tilt a) := ha.continuous.rexp
  refine ((h _ ((continuous_spin_at i).mul ht)).div (h _ ht) (ha.pos ν).ne').congr' ?_
  filter_upwards [ha.eventually,eventually_ge_atTop {i}] with Λ hΛ hi
  exact finite (hi (Finset.mem_singleton_self _)) hΛ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end

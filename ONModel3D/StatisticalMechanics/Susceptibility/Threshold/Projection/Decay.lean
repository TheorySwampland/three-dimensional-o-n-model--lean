module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Density.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Seed
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Pairing

/-! The decay estimate for a fixed neutral charge is stable under
arbitrary finite linear combinations and constant shifts. The bound
for a window obtained this way may depend on its lattice size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection

open QuantumFieldTheory.SpinField Critical Critical.Interaction Planar.Scaling Thermal
open NonGaussian (betaChi)
open PhaseDiagram Synchronous
open Bond.Single.Outer (seed seed_windows)
open Bond.Single.Germ (sample_spread spread link link_read)
open Infrared (sample Dipole)

variable {ν : State} {b ρ : ℝ} {S : LatticeFamily} {s : ℕ}

def rapid (ν : State) (ρ : ℝ) : Submodule ℝ Reading where
  carrier := {X | ∃ A : ℝ, ∀ t : ℝ, 1 ≤ t →
    t^ρ * ‖P ν t (Line.centered ν X)‖ ≤ A}
  zero_mem' := ⟨0,fun t _ => by simp⟩
  add_mem' := by
    rintro X Y ⟨A,hA⟩ ⟨B,hB⟩
    refine ⟨A+B,fun t ht => ?_⟩
    rw [map_add,map_add]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..)
      (Real.rpow_nonneg (zero_le_one.trans ht) ρ)).trans ?_
    rw [mul_add]
    exact add_le_add (hA t ht) (hB t ht)
  smul_mem' := by
    rintro c X ⟨A,hA⟩
    refine ⟨‖c‖*A,fun t ht => ?_⟩
    rw [map_smul,map_smul,norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hA t ht) (norm_nonneg c)

theorem mem_rapid {X : Reading} : X ∈ rapid ν ρ ↔
    ∃ A : ℝ, ∀ t : ℝ, 1 ≤ t → t^ρ * D ν (Line.center ν X) t ≤ A := Iff.rfl

theorem rapid_const (ν : State) (ρ c : ℝ) :
    (ContinuousMap.const _ c : Reading) ∈ rapid ν ρ := by
  have he : (ContinuousMap.const _ c : Reading) = c • (1 : Reading) := by ext; simp
  rw [he]
  apply Submodule.smul_mem
  rw [mem_rapid,Line.center,E_one,one_smul,sub_self]
  exact ⟨0,fun t _ => by simp [D]⟩

theorem rapid_cosine (hν : IsFreeBoundaryState betaChi ν)
    (hreg : Response.Regular Response.Window.family b betaChi) (hb : 0 ≤ b)
    (hρ : 0 < ρ) (hr : ρ < 3) {q : XY.Charge Site} (hq : ∀ z : Circle, q (fun _ => z) = 1) :
    cosine q ∈ rapid ν ρ :=
  mem_rapid.mpr (Density.cosine_bound hν hreg hb hq hρ hr)

theorem rapid_sample (hν : IsFreeBoundaryState betaChi ν)
    (hreg : Response.Regular Response.Window.family b betaChi) (hb : 0 ≤ b)
    (hρ : 0 < ρ) (hr : ρ < 3) (hS : IsRawField S)
    (z : Spacing → Spacing) (a : Spacing) {H : Dipole} (hH : H.Admissible) :
    sample hS z a H ∈ rapid ν ρ := by
  rw [sample_spread hS z a hH,spread]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have he : link i.1 i.2 = dipole i := by
    ext σ
    rw [link_read,dipole_apply]
  rw [he,dipole]
  apply rapid_cosine hν hreg hb hρ hr
  intro w
  change w / w = 1
  exact div_self' w

theorem window_decay (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (f : RealTest) (hreg : Response.Regular Response.Window.family b betaChi) (hb : 0 ≤ b)
    (hs : 0 < s) (hρ : 0 < ρ) (hr : ρ < 3) :
    ∃ A : ℝ, ∀ t : ℝ, 1 ≤ t → t^ρ * D ν (Orbit.window ν hS f hs) t ≤ A := by
  have hw : Orbit.window ν hS f hs ∈ rapid ν ρ := by
    rw [Orbit.window_eq]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun γ _ => ?_)
    rw [Infrared.center]
    exact Submodule.sub_mem _ (rapid_sample hν hreg hb hρ hr hS _ _
      (seed_windows.inner.admissible.rotate γ)) (rapid_const ν ρ _)
  rwa [mem_rapid,Line.center,E_apply,Orbit.window_mean,zero_smul,sub_zero] at hw

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection
end

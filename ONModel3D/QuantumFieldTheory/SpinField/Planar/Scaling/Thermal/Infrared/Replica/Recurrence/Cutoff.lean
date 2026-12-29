module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Recurrence.Mode

/-! Finite-dimensional radial bands give a stable finite
difference scheme. Above its cutoff the reflected estimate is
summable even after the loss at the far endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Recurrence

open Filter
open scoped Topology InnerProductSpace

open Stress QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Stress.Multiple.Expansion (Modes Index modes orthogonal_decay)
open Correlation (tick tick_unit tick_add tick_weight)
open Reheat.Reconstruction.Moment (weight_pow)
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ J e d a : ℝ} {x y : Space G Δ}
    {u : ℕ → Space G Δ} {r : List ℝ}
    {b : Modes G Δ J} {i : Index G Δ J}

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
include hc hb

theorem cutoff (h : Orbit e u) (hx : ∀ d < e, u 0 ∈ (Band G Δ d)ᗮ)
    (hf : FiniteDimensional ℝ (Band G Δ J)) :
    ∃ r : List ℝ, Stable r ∧ apply (1 :: r) u 0 ∈ (Band G Δ J)ᗮ := by
  classical
  let b := modes hc hb hf
  let s := Finset.univ.filter fun i => e < b.degree i
  let r := s.toList.map fun i => (2:ℝ)^(e-b.degree i)
  refine ⟨r,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have he := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
    exact ⟨by positivity,Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr he)⟩
  have hz : ∀ i, ⟪(b.basis i).val,apply (1 :: r) u 0⟫_ℝ = 0 := by
    intro i
    rcases lt_trichotomy (b.degree i) e with hd|hd|hd
    · exact apply_zero (below hc hb h hd hx) _ _
    · exact cancel hc hb h (List.mem_cons.mpr (Or.inl (by rw [hd,sub_self,Real.rpow_zero]))) _
    · exact cancel hc hb h (List.mem_cons.mpr (Or.inr (List.mem_map.mpr
        ⟨i,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩),rfl⟩))) _
  have hp := (b.residual (apply (1 :: r) u 0)).1
  simpa only [Modes.component,hz,zero_smul,Finset.sum_const_zero,sub_zero] using hp

theorem high (h : Orbit e u) (hJ : 0 ≤ J)
    (hu : u 0 ∈ (Band G Δ J)ᗮ) : Growth u ((2:ℝ)^(e-J)) := by
  refine ⟨‖u 0‖,norm_nonneg _,fun n => ?_⟩
  have he : u n = ((2:ℝ)^e)^n • flow G Δ (tick n) (u 0) := h n 0
  rw [he,norm_smul_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (orthogonal_decay hc hb hJ (tick_unit n) hu)
    (by positivity : 0 ≤ ((2:ℝ)^e)^n)).trans_eq ?_
  rw [tick_weight,weight_pow,sub_eq_add_neg,Real.rpow_add zero_lt_two,mul_pow]
  ring

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {v : ℕ → Space G Δ} {w : ℕ → F}

theorem transfer (h : Orbit e u) (hx : ∀ d < e, u 0 ∈ (Band G Δ d)ᗮ)
    (hf : FiniteDimensional ℝ (Band G Δ J)) (hJ : 0 ≤ J) (hd : 2*e < J)
    (hg : Gram u v w) (hv : Growth v ((2:ℝ)^e)) :
    ∃ z, Tendsto w atTop (𝓝 z) := by
  obtain ⟨r,hr,hu⟩ := cutoff hc hb h hx hf
  apply hg.limit hr (high hc hb (h.apply _) hJ hu) hv (by positivity) (by positivity)
  rw [← Real.rpow_add zero_lt_two]
  exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith only [hd])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Recurrence
end

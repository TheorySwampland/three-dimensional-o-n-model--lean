module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Value
import Mathlib.Tactic.Abel

/-! The adjacent-slot correction changes the weighted value by right composition with the period defect. Its unweighted total remains exactly the prescribed boundary column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Network
open Fold.Time
open Network.Flow (Wide Frame)
open Chart.Phase (along geometric folded)
open scoped Topology _root_.Ring Classical

variable {P : Type} [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {r : ℕ} {τ θ : ℝ} {κ : Type} {F : Frame κ} {o : F.Tables}
    {S : F.Quantity o (P × Fin r)}

local notation "G₀" => Fin r → ℝ
local notation "W₀" => P → ℝ
local notation "M₀" => (Fin r → ℝ) →L[ℝ] Fin r → ℝ
local notation "A₀" => (Fin r → ℝ) →L[ℝ] P → ℝ

def adjust (h : Flat τ S) (ht : 0 < τ) {A : F.Tables → (A₀)} (ha : AnalyticAt ℝ A o) :
    Flat τ S := h.adjust ht (((table (P := P) (r := r)).analyticAt _).comp ha)

theorem adjust_piece (h : Flat τ S) (ht : 0 < τ) {A : F.Tables → (A₀)}
    (ha : AnalyticAt ℝ A o) (T : F.Tables) (u : Wide) (n : ℤ) :
    piece τ u n ((adjust h ht ha).map T) =
      piece τ u n (h.map T) + (if n = 1 then A T else 0) - (if n = 0 then A T else 0) := by
  refine Flow.matrix_ext (κ := P) (ι := Fin r) fun p j => ?_
  rw [entry_piece,adjust,Flat.adjust_apply,Function.comp_apply,table_apply,map_sub,map_add,entry_piece]
  by_cases h₁ : n = 1
  · subst n
    simp only [ite_true,ite_eq_right one_ne_zero,Int.natAbs_one,pow_one,
      map_zero,sub_zero,mul_add,← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
  by_cases h₀ : n = 0
  · subst n
    simp only [ite_true,ite_eq_right h₁,Int.natAbs_zero,pow_zero,
      map_zero,add_zero,one_mul]
  simp only [ite_eq_right h₁,ite_eq_right h₀,map_zero,add_zero,sub_zero]

theorem adjust_value (h : Flat τ S) (ht : 0 < τ) {A : F.Tables → (A₀)}
    (ha : AnalyticAt ℝ A o) (T : F.Tables) (u : Wide) (hθ : τ < θ) {M : M₀}
    (hu : IsUnit (1+M))
    (he : ∀ i, recover θ i (charges θ (1+M)) = geometric (1+M) i) :
    value (adjust h ht ha) u θ M T = value h u θ M T + (A T).comp M := by
  refine ContinuousLinearMap.ext fun x => funext fun p => ?_
  have h₁ : HasSum (fun n : ℤ => if n = 1 then A T ((1+M) x) p else 0)
      (A T ((1+M) x) p) := by
    simpa only [ite_true] using hasSum_single (f := fun n : ℤ =>
      if n = 1 then A T ((1+M) x) p else 0) 1 (fun _ hn => ite_eq_right hn)
  have h₀ : HasSum (fun n : ℤ => if n = 0 then A T x p else 0) (A T x p) := by
    simpa only [ite_true] using hasSum_single (f := fun n : ℤ =>
      if n = 0 then A T x p else 0) 0 (fun _ hn => ite_eq_right hn)
  let L := ContinuousLinearMap.apply ℝ ℝ x
  have h' := (L.hasSum (value_sum h u T p ht hθ hu he)).add h₁
  have hs := L.hasSum (value_sum (adjust h ht ha) u T p ht hθ hu he)
  have hh := hs.unique ((h'.sub h₀).congr_fun (g := fun n =>
    L (Chart.Phase.folded ((test p).comp (piece τ u n ((adjust h ht ha).map T))) M n)) (by
      intro n
      rw [adjust_piece]
      change (piece τ u n (h.map T) + (if n = 1 then A T else 0) -
        (if n = 0 then A T else 0)) (along (1+M) n x) p =
        piece τ u n (h.map T) (along (1+M) n x) p +
          (if n = 1 then A T ((1+M) x) p else 0) - (if n = 0 then A T x p else 0)
      by_cases h₁ : n = 1
      · subst n
        simp [along]
      by_cases h₀ : n = 0
      · subst n
        simp [along]
      simp [h₁,h₀]))
  change value (adjust h ht ha) u θ M T x p =
    value h u θ M T x p + A T ((1+M) x) p - A T x p at hh
  rw [hh,show (1+M) x = x + M x by rfl,map_add,Pi.add_apply]
  change value h u θ M T x p + (A T x p + A T (M x) p) - A T x p =
    value h u θ M T x p + A T (M x) p
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end

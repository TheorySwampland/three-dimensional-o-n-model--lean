module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm

/-! A single scale ratio attenuates the wall prediction of any
bounded Borel probe after subtraction of a constant. All estimates
are homogeneous in the original first absolute prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Classical Topology
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg gibbsAverage)
open Stress.Fixed.Construction (cubeWall freeCube prediction_wall)
open Stress.Fixed.Construction.WallGate
open NonGaussian (betaChi)
open Critical (mem_box_norm)
open Critical.Cut (box_subset)

variable {r m R k : ℕ} {σ C K d M ε : ℝ} {F G H : Observable}

theorem recenter_price (ht : Current.BoundedTwist) (he : 0 < ε) :
    ∃ n ≥ 1, ∀ᶠ r : ℕ in atTop, ∀ F : Observable, IsBoundedObservable F →
      DependsOn F (box r : Set Site) →
        ∃ c : ℝ, prediction (F - constant c) (n*r) ≤ ε * prediction F r := by
  obtain ⟨D,hD,hd⟩ := Stress.Fixed.Construction.predictionComparison ht
  obtain ⟨M,hM,h⟩ := clip ht
  obtain ⟨b,hb,hb'⟩ := h (ε/2/D) (by positivity)
  obtain ⟨k,hk,hk'⟩ := bounded_decay ht (show 0 < ε/2/M by positivity)
  have hl : Tendsto (fun r : ℕ => b*r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_mul_of_pos_left r (by omega : 0 < b)) tendsto_id
  refine ⟨k*b,Nat.mul_pos hk (by omega),?_⟩
  filter_upwards [hb',hl.eventually hd,eventually_gt_atTop 0] with r hg hc hr F hf hs
  obtain ⟨G,hG,hG',hu,hv⟩ := hg F hf hs
  have hbr : r ≤ b*r := Nat.le_mul_of_pos_left _ (by omega)
  have hlarge : b*r ≤ k*(b*r) := Nat.le_mul_of_pos_left _ hk
  have ha : DependsOn (F-G) (box (b*r) : Set Site) :=
    fun _ _ he' => congrArg₂ (· - ·) (Stress.Fixed.dependsOn_box_mono hbr hs he') (hG' he')
  have hw := (hc _ (hf.sub hG) ha _ hlarge).trans (mul_le_mul_of_nonneg_left hv hD.le)
  obtain ⟨c,ht'⟩ := hk' _ (hr.trans_le hbr) G hG hG' _ hu
  refine ⟨c,?_⟩
  rw [mul_assoc,show F - constant c = (F-G)+(G-constant c) by abel]
  refine (Stress.Fixed.prediction_add_le (hf.sub hG) (hG.sub (bounded_constant _)) _).trans
    ((add_le_add hw ht').trans_eq ?_)
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cover
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Order.Filter.AtTopBot.Floor

/-! The rough wall comparison and the three filter estimates hold
with common constants on the same part of the physical trajectory. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open Critical Critical.Interaction Filter NonGaussian Set Real
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter
open Selection.Speed (spacing)
open scoped Topology

structure Access (g : Control) (ν : Grid.Law) (Y : ℝ → FieldLaw 2)
    (O : Set (FieldLaw 2)) (T : ℝ) : Prop where
  start : 1 ≤ T
  large : ∀ t ≥ T, 4 ≤ exp t
  scale : ∀ t ≥ T, Y t ∈ O → ∃ B ∈ Icc 4 g.C, Scaled ν (exp t) B g.δ g.C
  transfer : ∀ t ≥ T, ∀ X, Reading ν (exp t) X → ∀ s ≥ exp t,
    prediction X ⌊s⌋₊ ≤ g.C * prediction X ⌊exp t⌋₊

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest} {F : Set (FieldLaw 2)}

theorem access (h : Available ν S p F 4) (K : ℝ) :
    ∃ g : Control, K+2 ≤ g.C ∧ ∃ O : Set (FieldLaw 2), (∀ P ∈ F, O ∈ 𝓝 P) ∧
      ∃ T : ℝ, Access g ν (law ν S (probeUnit ν S p) ∘ spacing) O T := by
  obtain ⟨δ,hδ,C,_,D,hD,O,hO,he⟩ := h
  obtain ⟨P,_,hp⟩ := predictionComparison Current.bounded_twist
  let A := max D (max C (max P (K+2)))
  have hd : D ≤ A := le_max_left ..
  have hc : C ≤ A := le_max_of_le_right (le_max_left ..)
  have hP : P ≤ A := le_max_of_le_right (le_max_of_le_right (le_max_left ..))
  have hk : K+2 ≤ A := le_max_of_le_right (le_max_of_le_right (le_max_right ..))
  let g : Control := ⟨A,min δ 1,hD.trans hd,lt_min hδ one_pos,min_le_right ..⟩
  have ht : Tendsto (fun t : ℝ => ⌊exp t⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp tendsto_exp_atTop
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_exp_atTop.eventually_ge_atTop 4).and
      ((tendsto_exp_atTop.eventually he).and (ht.eventually hp))))
  refine ⟨g,hk,O,hO,T,(hT T le_rfl).1,fun t h => (hT t h).2.1,?_,?_⟩
  · intro t hT' hy
    have h₁ := (hT t hT').2.2.1
    rw [log_exp] at h₁
    obtain ⟨B,hB,hs⟩ := h₁ hy
    exact ⟨B,⟨hB.1,hB.2.trans hd⟩,
      hs.relax (le_trans (by norm_num) hB.1) (min_le_left ..) hc⟩
  intro t hT' X hX s hs
  exact ((hT t hT').2.2.2 X hX.bounded hX.support _ (Nat.floor_mono hs)).trans
    (mul_le_mul_of_nonneg_right hP (prediction_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

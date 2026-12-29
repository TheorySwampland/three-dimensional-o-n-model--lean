module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Total.High
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each enlargement raises the moment order by one half and
adds at most one copy of the starting budget. The constants for
both estimates are chosen before the row and the radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {b : Length.Band} {A : Cost} {r n t k p : ℕ} {B K T : ℝ}

def Bound (b : Length.Band) (A : Cost) (r n t p j : ℕ) (B U V : ℝ) : Prop :=
  (∫ σ, total A r n t σ ^ (2*p) ∂(Spatial.reference b t 0).toMeasure) ≤ U * B^(2*p) ∧
  ∃ c : ↥(box n) → ℝ, (∀ i, 0 < c i) ∧ (∑ i, c i) ≤ ((j:ℝ)+1)*B ∧
    ∀ i, (∫ σ, Real.sqrt (row A r n t i σ)^(2+j) ∂(Spatial.reference b t 0).toMeasure) ≤
      V * Real.sqrt (c i)^(2+j)

variable {j : ℕ} {U V : ℝ}

theorem Bound.next (h : Bound b A r n t p j B U V) (hc : Local b A)
    (ha : Passage K) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (ht : n ≤ t) (hn : 1 ≤ n) (hr : 2*r ≤ n)
    (hk : 2+j+1 ≤ 2*p) (hB : 0 < B) :
    Bound b A r n (256*t) p (j+1) B (K*U) (K*V+(2:ℝ)^(2*p)*(1+K*U)) := by
  obtain ⟨hu,c,hc₀,hs,hv⟩ := h
  have ht' := (hc.total_power ha ht hn hr (by omega : 1 ≤ 2*p)).trans
    ((mul_le_mul_of_nonneg_left hu hK).trans_eq (mul_assoc _ _ _).symm)
  have hT := hc.continuous_total r n (256*t)
  have hy := high hk hB hT.measurable (hc.total_nonneg _ _ _)
    ((hT.pow _).integrable_of_hasCompactSupport (.of_compactSpace _)) ht'
  let F := row A r n (256*t)
  have hw (i : ↥(box n)) :
      (∫ σ, Real.sqrt (F i σ)^(2+j)*weight B F i σ
        ∂(Spatial.reference b (256*t) 0).toMeasure) ≤
      K*V * Real.sqrt (c i)^(2+j) * (∫ σ, weight B F i σ ∂(outer b t).toMeasure) := by
    refine (hc.row_power ha ht hn hr (by omega : 2 ≤ 2+j) hB i).trans
      (mul_le_mul_of_nonneg_right ?_
        (integral_nonneg (weight_nonneg hB (hc.row_nonneg _ _) i)))
    exact (mul_le_mul_of_nonneg_left (hv i) hK).trans_eq (mul_assoc _ _ _).symm
  obtain ⟨d,hd,he,hf⟩ := Tower.raise (by omega : 1 ≤ 2+j) hB (mul_nonneg hK hV) hc₀
    (hc.row_continuous _ _) (hc.row_nonneg _ _) hy hw
  refine ⟨ht',d,hd,he.trans ((add_le_add hs le_rfl).trans_eq ?_),hf⟩
  push_cast
  ring

theorem layers (ht : Current.BoundedTwist) (hU : 0 < U) (hV : 0 < V)
    (hk : 2+j ≤ 2*p) :
    ∃ U' V' : ℝ, 0 < U' ∧ 0 < V' ∧
      ∀ {b : Length.Band} {A : Cost} {r n : ℕ} {B : ℝ},
      Local b A → 1 ≤ n → 2*r ≤ n → 0 < B → Bound b A r n n p 0 B U V →
        Bound b A r n (256^j*n) p j B U' V' := by
  obtain ⟨K,hK,ha⟩ := passage ht
  have hk' := zero_lt_one.trans_le hK
  induction j with
  | zero =>
    refine ⟨U,V,hU,hV,?_⟩
    intro b A r n B _ _ _ _ h
    simpa only [pow_zero,one_mul] using h
  | succ j ih =>
    obtain ⟨u,v,hu,hv,h⟩ := ih (by omega)
    refine ⟨K*u,K*v+(2:ℝ)^(2*p)*(1+K*u),by positivity,by positivity,?_⟩
    intro b A r n B hc hn hr hB hh
    rw [pow_succ',mul_assoc]
    exact (h hc hn hr hB hh).next hc ha hk'.le hv.le
      (Nat.le_mul_of_pos_left _ (by positivity)) hn hr hk hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
end

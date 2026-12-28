module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Left
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Result
import Mathlib.Tactic.Abel

/-! One remote ordinary leg in each first-copy reading of the exchange
in large-charge/gaussmark.md (6). The partner chosen in the exchange
changes the number of ordinary or double labels in the near region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple

open Collision (State)
open Collision.Fusion Collision.Fusion.Estimate Collision.Fusion.Estimate.Triple

open NonGaussian NearLeg.Label NearLeg.Mirror Bridge.Arm
open Dipole.Label (atSites doubles)

/-- A uniform one-remote-leg constant controls all rows of the first column. -/
theorem left :
  ∃ C : ℝ, 0 < C ∧ ∀ {ν : State}, Active ν → ∀ {x u v y z w : Site} {k s : ℕ} {W m : ℝ},
    0 ≤ W → [u,v,y,z,w].Nodup → (∀ a ∈ [y,w], ¬ NearLeg.Label.zone s a u) →
    ∀ h : Location {y,z,w,v} u x k s,
    NearLeg.Label.Estimate ν h.domain (fee ν s x W) (rate ν s) m 3 →
    let d := Threshold.axial ν s
    (∀ t ∈ [w,y], first ν x u v y z w t ≤ C * W * d * m^2) ∧
    first ν x u v y z w u ≤ C * W * m^3 ∧
    first ν x u v y z w (tip s 0 y) ≤ C * W * d * m^3 := by
  obtain ⟨C, hC, hlevel⟩ := Return.Label.uniform 3 4
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro ν hν x u v y z w k s W m _ hn ha h e
  have hl := initial_layout h hn ha
  have hb := hlevel hν e le_rfl
  have hx : fee ν s x W x = W / rate ν s := ite_eq_left rfl
  have hu : fee ν s x W u = rate ν s := ite_eq_right h.distinct
  have hv := e.base v (by change v ∈ ({y,z,w,v} : Set Site); simp)
  have hy : y ∈ h.domain.centers := by change y ∈ ({y,z,w,v} : Set Site); simp
  have hw := e.base w (by change w ∈ ({y,z,w,v} : Set Site); simp)
  have ht := e.near y hy _ ((h.choice 0) _ hy).1
  have hr := Return.Label.rate_pos hν s
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro t ht'
    rcases List.mem_cons.mp ht' with htw | hty
    · rw [htw, first_w]
      refine (hb _ _ _ _ (by norm_num) (by norm_num)
        (hl.flip.perm (List.Perm.swap w y [])).demote.flip (by norm_num)).trans_eq ?_
      simp only [cost, price_cons, price_nil, List.length_cons, List.length_nil, hx, hv,
        hw, hu, ← Return.Label.rate_sq hν]
      field_simp
      ring
    rw [List.mem_singleton.mp hty, first_y]
    refine (hb _ _ _ _ (by norm_num) (by norm_num) hl.flip.demote.flip (by norm_num)).trans_eq ?_
    simp only [cost, price_cons, price_nil, List.length_cons, List.length_nil, hx, hv,
      e.base y hy, hu, ← Return.Label.rate_sq hν]
    field_simp
    ring
  · rw [first_u]
    refine (hb _ _ _ _ (by norm_num) (by norm_num) (hl.remove (List.Perm.refl [u]))
      (by norm_num)).trans_eq ?_
    simp only [cost, price_cons, price_nil, List.length_cons, List.length_nil, hx, hv]
    field_simp
    ring
  · rw [first_tip]
    refine (hb _ _ _ _ (by norm_num) (by norm_num) (hl.receive (h.choice 0) List.mem_cons_self)
      (by norm_num)).trans_eq ?_
    simp only [cost, price_cons, price_nil, List.length_cons, List.length_nil,
      hx, ht, hv, hu, ← Return.Label.rate_sq hν]
    field_simp
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple

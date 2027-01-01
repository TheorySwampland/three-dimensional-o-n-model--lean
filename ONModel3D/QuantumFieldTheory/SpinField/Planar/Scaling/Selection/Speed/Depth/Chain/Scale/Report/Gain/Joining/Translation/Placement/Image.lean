module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Placement
import Mathlib.Tactic.Linarith

/-! Place all compact tests used by a single tight word in one spherical cell. The law comparison holds for the entire observation record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

variable {μ : FieldLaw 2} {Z : Finset Site} {m N : ℕ} {i : Site}

open Spherical.Atlas
variable {s : Resolution} {z x : Point 2} {i : Fin (s.count m)} {d : Spacing} {c ε : ℝ}

variable {Δ : ℝ}

def probe : Spacing := ⟨1,one_pos⟩

theorem probe_support (i : Index) : tsupport ⇑(tests i) ⊆ probeBall probe := by
  intro x hx
  have hh : ‖x‖ ≤ 1/2 := tests_supported i hx
  exact (Collision.Ring.radius_le_two_norm x).trans (show 2*‖x‖ ≤ (1:ℝ) by linarith)

def At (s : Resolution) (m : ℕ) (i : Fin (s.count m)) (d : Spacing) (z : Point 2) (Δ : ℝ)
    (v : Cell μ U (Recovery.Smooth.Exterior.outside (margin m))) :=
  (∀ j, HasCompactSupport ⇑(v.image j)) ∧
  (∀ j x, x ∈ probeBall probe →
    v.image j (d.val • (s.site m i probe x - z)) =
      (d.val * s.scaleAt m i probe x) ^ (Δ-3) • tests j x) ∧
  ∀ j, tsupport ⇑(v.image j) ⊆ (fun x => d.val • (s.site m i probe x - z)) '' tsupport ⇑(tests j)

theorem Clear.cell (h : Clear s m i d z) (hc : Stress.ConformalLaw μ Δ) (hu : Tight U) :
    ∃ v : Cell μ U (Recovery.Smooth.Exterior.outside (margin m)), At s m i d z Δ v := by
  obtain ⟨v,hv⟩ := exists_decoder hu
  obtain ⟨f,hf⟩ := s.place m i probe hc (fun j : Index => j.property.1) probe_support
  have hp := joint_move hc hf.compact d (-(d.val • z))
  refine ⟨⟨v,hv,_,hf.law.trans hp.law,fun j x hx => ?_⟩,
    hp.compact,fun j x hx => ?_,fun j y hy => ?_⟩
  · obtain ⟨y,hy,rfl⟩ := hp.support j hx
    change d.val • y + -(d.val • z) ∈ Recovery.Smooth.Exterior.outside (margin m)
    rw [← sub_eq_add_neg,← smul_sub]
    exact h.outside (s.place_support m i probe hf probe_support j hy)
  · rw [smul_sub,sub_eq_add_neg,hp.point j _ (Set.mem_univ _),hf.point j x hx,smul_smul,
      Real.mul_rpow d.property.le (s.scaleAt_pos m i probe x).le,tests]
  obtain ⟨w,hw,rfl⟩ := hp.support j hy
  obtain ⟨x,hx,rfl⟩ := hf.support j hw
  exact ⟨x,hx,by simp only [sub_eq_add_neg,smul_add,smul_neg]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end

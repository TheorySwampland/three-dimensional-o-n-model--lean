module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Cost

/-! At a resolved pair of words the separated-point estimates extend
to nearby words, allowing repeated labels of either sign. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {X Y : List (Point 2)}

theorem Close.trans {δ ε : ℝ} {P Q : List (Point 2)} (hp : Close δ P Q) (hq : Close ε Q X) :
    Close (δ + ε) P X := by
  refine List.forall₂_of_length_eq_of_get (hp.length_eq.trans hq.length_eq) fun i hi hj => ?_
  have hm : i < Q.length := hi.trans_eq hp.length_eq
  exact (dist_triangle _ _ _).trans_lt
    (add_lt_add (List.Forall₂.get hp hi hm) (List.Forall₂.get hq hm hj))

theorem Resolved.neighborhood (hr : Resolved ν z X Y) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hd : X.Disjoint Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A B, Close δ A X → Close δ B Y →
      |joint ν z A B - joint ν z X Y| ≤ ε := by
  obtain ⟨ρ,hρ,hgap⟩ := close_gap hd
  obtain ⟨r,hr',he⟩ := hr ε hε
  refine ⟨min ρ (r / 2), lt_min hρ (half_pos hr'), fun A B ha hb => ?_⟩
  have hab : A.Disjoint B := by
    intro x hx hy
    have hx' := hgap A B (ha.mono (min_le_left _ _)) (hb.mono (min_le_left _ _)) x hx x hy
    exact hρ.not_ge (hx'.trans_eq (dist_self _))
  have hnear : Estimate ν z A B (joint ν z X Y) ε := by
    refine ⟨r / 2, half_pos hr', fun P N hi hp hn => he P N hi ?_ ?_⟩
    · exact (hp.trans (ha.mono (min_le_right _ _))).mono (add_halves r).le
    · exact (hn.trans (hb.mono (min_le_right _ _))).mono (add_halves r).le
  exact hnear.joint_le h hg hab hε.le

theorem Resolved.tendsto_joint (hr : Resolved ν z X Y) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hd : X.Disjoint Y)
    {ι : Type*} {L : Filter ι} {A B : ι → List (Point 2)}
    (ha : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Close δ (A i) X)
    (hb : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Close δ (B i) Y) :
    Tendsto (fun i => joint ν z (A i) (B i)) L (𝓝 (joint ν z X Y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := hr.neighborhood h hg hd (half_pos hε)
  filter_upwards [ha δ hδ, hb δ hδ] with i hi hj
  rw [Real.dist_eq]
  exact (he _ _ hi hj).trans_lt (half_lt_self hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

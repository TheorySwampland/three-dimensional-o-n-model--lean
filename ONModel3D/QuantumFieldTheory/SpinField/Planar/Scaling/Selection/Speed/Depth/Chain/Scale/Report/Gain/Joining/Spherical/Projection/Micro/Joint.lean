module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Reweight

/-! A common microscopic section for the low-band query and the larger graph norm.
The two readings agree for every pair of tests matching on the smaller graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro

section


open Network Network.Flow Letter.Period.Magnetic
open Slot (Local Mass point)
open Critical (Spacing)
open Filter Finset Real
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {u s : ℝ}

variable {C : ℝ} {η θ : Wide}

variable {a : Spacing} {hp : 0 ≤ F.protect} {hs : s ≤ 1}
    {ha : a.val ≤ s} {ht : ∃ l : ℤ, a.val = F.period^l}
    {δ : ℝ} {x y : Mass F u}

theorem Paired.compatible (hy : Paired η hp hs a ha ht C θ.val δ x y)
    (hC : F.cost ≤ C) (hθ : η.val ≤ θ.val) (L P : Table.Map (Local F u))
    (h : ∀ (w : Local F u) (hw : Plain w.val),
      N.eval _ (point η (small hp w hs a ha ht hw)) L =
        N.eval _ (copy C θ.val (small hp w hs a ha ht hw)) P) :
    N.eval _ (reweight hC hθ y) L = N.eval _ y P := by
  obtain ⟨R,hR⟩ := reweight_test hC hθ L
  rw [hR,← sub_eq_zero,← map_sub]
  have he : N.eval _ x 0 = N.eval _ y (R-P) := by
    refine hy 0 (R-P) fun w hw => ?_
    rw [map_zero,map_smul,_root_.smul_apply,map_sub,← hR,
      reweight_copy hC hθ _ (plain s a w.val),h w hw,sub_self,smul_zero]
  exact he.symm.trans (map_zero _)

end

open Network Network.Flow Letter.Period.Magnetic
open Slot (Local Mass point)
open Critical (Spacing)
open Atlas.Column Calibration.High
open Network.Eliminate (low)
open Filter Finset
open scoped Topology Classical
open Mark (negative)
open Mark.Orbit (push)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {t : Kit X.F u Δ η}

local notation "U" => low Q Δ p
local notation "E" => Mass X.F u

variable {s : ℝ} (c : Selected X t) (hp : 0 ≤ X.F.protect) (hs : s ≤ 1)
    (a : Spacing) (ha : a.val ≤ s) (ht : ∃ l : ℤ, a.val = X.F.period^l)

theorem joint (R : U ≃L[ℝ] U)
    (hR : ∀ (w : Local X.F u) (hw : Plain w.val),
      X.m.Q (((s/a.val)^Δ)^w.val.1 • point η (small hp w hs a ha ht hw)) =
        R (X.m.Q (point η w)))

    (C : ℝ) (θ : Wide) (hC : X.F.cost ≤ C) (hθ : η.val ≤ θ.val)
    (hl : Placement.loss X.F θ.val ≤ t.σ) :
    ∃ y : ℝ → U →L[ℝ] E, AnalyticAt ℝ y Δ ∧
      (∀ x, X.m.Q (reweight hC hθ (y Δ x)) = R x) ∧ ∀ᶠ δ in 𝓝 Δ,
      (∀ z, Paired η hp hs a ha ht C θ.val δ (c.injection δ z) (y δ z)) ∧
      ∀ spin : U →L[ℝ] U, (∀ w : E, X.m.Q (push negative w) = spin (X.m.Q w)) →
        ∀ x, push negative (y δ x) = y δ (spin x) := by
  obtain ⟨y,hy,he⟩ := repriced_signed c hp hs a ha ht C θ (X.F.cost_pos.trans_le hC) hl
  refine ⟨y,hy,?_,he⟩
  intro x
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro l
  let f := l.toContinuousLinearMap
  obtain ⟨L,hL⟩ := Coordinate.tested X (f.comp R.toContinuousLinearMap)
  obtain ⟨P,hP⟩ := Coordinate.tested X f
  dsimp only at hL hP
  obtain ⟨T,hT⟩ := reweight_test hC hθ P
  have h := he.self_of_nhds.1 x L T (fun w hw => by
    rw [← hT,map_smul,reweight_copy hC hθ _ (plain s a w.val),← hL,← hP,hR w hw]
    rfl)
  rw [← hT,← hL,← hP,c.variation_project] at h
  rw [map_sub]
  exact sub_eq_zero.mpr h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end

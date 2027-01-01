module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Repriced

/-! Specialize to the original graph norm and recover the low-band map from
its action on plain point masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro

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

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem plain_copy {F : Frame κ} (η : Wide) (w : Local F u) (hw : Plain w.val) :
    copy F.cost η.val w = point η w := by
  have hc : count w.val.2 = 0 := sum_eq_zero fun i _ => hw i
  rw [copy,point,tariff,Slot.price,hc,pow_zero,mul_one]

def Same (δ : ℝ) (x y : E) : Prop :=
  ∀ L R : Table.Map (Local X.F u), (∀ w : Local X.F u, ∀ hw : Plain w.val,
    N.eval _ (point η w) L =
      N.eval _ (((s/a.val)^δ)^w.val.1 • point η (small hp w hs a ha ht hw)) R) →
    N.eval _ x L = N.eval _ y R

theorem injected (R : U ≃L[ℝ] U)
    (hR : ∀ (w : Local X.F u) (hw : Plain w.val),
      X.m.Q (((s/a.val)^Δ)^w.val.1 • point η (small hp w hs a ha ht hw)) =
        R (X.m.Q (point η w))) :
    ∃ j : ℝ → U →L[ℝ] E, AnalyticAt ℝ j Δ ∧ (∀ x, X.m.Q (j Δ x) = R x) ∧
      ∀ᶠ δ in 𝓝 Δ, (∀ z, Same (X := X) hp hs a ha ht δ (c.injection δ z) (j δ z)) ∧
      ∀ spin : U →L[ℝ] U, (∀ w : E, X.m.Q (push negative w) = spin (X.m.Q w)) →
        ∀ x, push negative (j δ x) = j δ (spin x) := by
  obtain ⟨j,hj,he⟩ := repriced_signed c hp hs a ha ht X.F.cost η X.F.cost_pos t.loss
  have hh {δ : ℝ} {x y : E} (h : Paired η hp hs a ha ht X.F.cost η.val δ x y) :
      Same (X := X) hp hs a ha ht δ x y := by
    intro L P hP
    refine h L P fun w hw => ?_
    rw [plain_copy η _ (plain s a w.val),hP w hw]
  refine ⟨j,hj,?_,he.mono fun _ h => ⟨fun z => hh (h.1 z),h.2⟩⟩
  intro x
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro l
  let f := l.toContinuousLinearMap
  obtain ⟨L,hL⟩ := Coordinate.tested X (f.comp R.toContinuousLinearMap)
  obtain ⟨P,hP⟩ := Coordinate.tested X f
  dsimp only at hL hP
  have h := hh (he.self_of_nhds.1 x) L P (fun w hw => by
    rw [← hL,← hP,hR w hw]
    rfl)
  rw [← hL,← hP,c.variation_project] at h
  rw [map_sub]
  exact sub_eq_zero.mpr h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end

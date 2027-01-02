module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Round
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Mount

/-! Spell out the two possible readings of each letter on the one
ambient table. An interior letter uses the exact terminal report
for its own level. Every other letter uses the old observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Network Network.Flow TreeJet Critical Reference
open Flow.Mark (Book Leg)
open WordJet (Direction)
open QFTInfra.Foundation (Point)
open Reconcile
open Relay.Layout (Readout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A : Type} [Fintype κ] [Fintype A] {b : Book κ} {F : Frame κ} {t : F.Tone}
    {m N J j B n n₀ : ℕ} {R ρ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {p : Site} {z : Point 2}
    (h : Relay.Layout.Context K N J B n p R ρ F b ε r)
    (f : ℕ → Readout A Direction m N J ρ)
    (M : Signal.Mark → (↥(Relay.Layout.domain m J) → A) → Direction)

local notation "d" => Signal.step F j
local notation "V" => joint b t z r n₀ j (Endpoint.measured h f) M

theorem mixed (hc : p = Collision.cell d (z-origin t)) (hn : n₀ ≤ n) (a : Leg) :
    let m₀ := tied F b z (origin t) d r n₀ a
    if e : Location.known F b d r n₀ (shift (-z) a) then
      let x := e.choose
      let q := Relay.Layout.mark p b.unit (Relay.Layout.level F.ratio r x.index) x.point x.color
      m₀ = q ∧ V a = report (((h.plan.zone x.index (x.valid.trans hn)).foot x.bound).sample h.interior)
        (f x.index q)
    else V a = M m₀ := by
  intro m₁
  by_cases e : Location.known F b d r n₀ (shift (-z) a)
  · let x := e.choose
    have ha : shift z (Location.label F d r x) = a := by
      rw [show Location.label F d r x = _ from e.choose_spec]
      simpa only [neg_neg] using shift_back (-z) a
    have hx : m₁ = Relay.Layout.mark p b.unit (Relay.Layout.level F.ratio r x.index) x.point x.color := by
      rw [hc,← tied_label F z (origin t) d r x,ha]
    rw [dite_eq_left e]
    have hv : V a = Endpoint.measured h f x.index x.point x.color := by
      rw [← ha]
      exact extend_matching F b z d r n₀ (Endpoint.measured h f)
        (M ∘ lattice d (origin t)) x
    exact ⟨hx,hv.trans (Endpoint.measured_at h f (x.valid.trans hn) _ x.bound _)⟩
  have hn' : ¬ known F b z d r n₀ a := e
  rw [dite_eq_right e,joint,extend,ite_eq_right hn']
  change M (lattice d (origin t) a) = M (tied F b z (origin t) d r n₀ a)
  rw [tied,ite_eq_right hn']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end

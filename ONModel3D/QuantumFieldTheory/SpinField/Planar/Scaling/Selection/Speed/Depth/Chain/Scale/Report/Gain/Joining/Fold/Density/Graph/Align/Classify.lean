module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Mixed

/-! Each remaining physical leg either has a unique terminal position
in the measured panel, or is read on the exterior list. The report
in the first case still uses its original observation kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Network Network.Flow TreeJet Critical Reference
open Flow.Mark (Book Leg)
open WordJet (Direction)
open QFTInfra.Foundation (Point)
open Reconcile
open Relay.Layout (Readout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Limb (tied origin lattice joint)
open scoped Classical

variable {κ A : Type} [Fintype κ] [Fintype A] {b : Book κ} {F : Frame κ} {t : F.Tone}
    {m N J j B n n₀ : ℕ} {R ρ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {p : Site} {z : Point 2}
    (h : Relay.Layout.Context K N J B n p R ρ F b ε r)
    (f : ℕ → Readout A Direction m N J ρ)
    (M : Signal.Mark → (↥(Relay.Layout.domain m J) → A) → Direction)

local notation "d" => Signal.step F j
local notation "V" => joint b t z r n₀ j (Endpoint.measured h f) M
local notation "T" => tied F b z (origin t) d r n₀

theorem classify (hc : p = Collision.cell d (z-origin t)) (hn : n₀ ≤ n) (a : Leg) :
    (∃ x : Location.Index b n₀, Limb.shift z (Location.label F d r x) = a ∧
      let q := Relay.Layout.mark p b.unit (Relay.Layout.level F.ratio r x.index) x.point x.color
      T a = q ∧ V a = report (((h.plan.zone x.index (x.valid.trans hn)).foot x.bound).sample h.interior)
        (f x.index q)) ∨
    (¬ Limb.known F b z d r n₀ a ∧ T a = lattice d (origin t) a ∧ V a = M (T a)) := by
  have hm := Limb.mixed h f M hc hn a
  by_cases he : Location.known F b d r n₀ (Limb.shift (-z) a)
  · left
    simp only [dite_eq_left he] at hm
    refine ⟨he.choose,?_,hm⟩
    rw [he.choose_spec]
    simpa only [neg_neg] using Limb.shift_back (-z) a
  right
  simp only [dite_eq_right he] at hm
  have he' : ¬ Limb.known F b z d r n₀ a := he
  exact ⟨he',by rw [tied,ite_eq_right he'],hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end

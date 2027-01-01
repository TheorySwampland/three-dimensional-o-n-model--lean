module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Volume

/-! Read a cubic column, a translated difference and the packed central test against one fixed remote family of probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open Recovery.Local (Window Margin)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open Flow.Slot (scale Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local.Point (pointMap pointMap_apply)
open Recovery.Local.Grid (selected point)
open Mark.Book (Remote)

variable {η : Wide} {γ : ℝ} {j : ℕ} {r : Room F q η γ}
    {P : Probes n F q} {Q : Probes n F u} {R : Family → Jet ℂ n}
    {V I : Values n (Mass F q)}
    {A : ℕ → Values n (Mass F q) →L[ℝ] Values n (Mass F q)}
    {h₀ : 0 ≤ q} {h : Window F q u k S a}


structure Expansion (r : Room F q η γ) (h₀ : 0 ≤ q) (P : Probes n F q)
    (A : ℕ → Values n (Mass F q) →L[ℝ] Values n (Mass F q))
    (j : ℕ) (V I : Values n (Mass F q)) : Prop where
  cubic : ∀ l O, Remote F O → pair (P O) (shrinkJet r l V) =
    pair (P O) ((scale F l).val^3 • V)
  shifted : ∀ (x : Point 2) (hx : ‖x‖ + (scale F j).val*q ≤ q), ‖x‖ ≤ (scale F j).val →
    ∀ l O, Remote F O → pair (P O) (shrinkJet r l (difference r j hx h₀ V)) =
      pair (P O) (A l (difference r j hx h₀ V))
  packed : ∀ l O, Remote F O → pair (P O) (shrinkJet r l I - (scale F (j+l)).val^3 • V) =
    pair (P O) (A l I)

theorem scaled_density (h : Window F q u k S a) (r : Room F q η γ)
    (V : Values n (Mass F q)) (W : Fin k → Values n (Mass F q)) (y : S) (l : ℕ) :
    (a.val * (scale F l).val)^3 • volumeDensity r.fit.one η h r.upper V W y =
      pointMap h η r.fit.one r.upper W y ((scale F l).val^3 • V) := by
  rw [volumeDensity,mul_pow,smul_smul,mul_comm (a.val^3),mul_inv_cancel_right₀
    (pow_ne_zero _ a.property.ne'),map_smul]

variable (e : Expansion r h₀ P A j V I) (hc : Clearance h)
    (p : Full.Chart η P R) (g : Full.Chart η Q R) (hr : Initial.Place.Invariant F R)
    (W : Fin k → Values n (Mass F q)) (l : ℕ)

include e hc p g hr in
theorem packed_error (y : S) (i : Receiver n F u) :
    listen Q i (pointMap h η r.fit.one r.upper W y (shrinkJet r l I) -
      (a.val * (scale F (j+l)).val)^3 • volumeDensity r.fit.one η h r.upper V W y) =
      listen Q i (pointMap h η r.fit.one r.upper W y (A l I)) := by
  rw [scaled_density h r,← map_sub]
  exact Clearance.move h hc p g hr r.fit.one r.upper W y (e.packed l) i

include e hc p g hr in
theorem oscillation_error (hp : ∃ p : ℤ, a.val = F.period^p)
    (hj : (scale F j).val * (1+q) ≤ q)
    (y z : S) (hd : ‖y.val-z.val‖ ≤ a.val * (scale F (j+l)).val) :
    ∃ X : Values n (Mass F q), ‖X‖ ≤ 2 * (ceiling F η j * ‖V‖) ∧
      ∀ i : Receiver n F u,
        listen Q i ((a.val * (scale F (j+l)).val)^3 •
          (volumeDensity r.fit.one η h r.upper V W y - volumeDensity r.fit.one η h r.upper V W z)) =
        listen Q i (pointMap h η r.fit.one r.upper W y (A l X)) := by
  rw [scale_add,← mul_assoc] at hd
  obtain ⟨x,hx,hb,hz⟩ := shift_exists j l a hj y.val z.val hd
  refine ⟨_,difference_bound r j hb h₀ V,fun i => ?_⟩
  have hu (t : S) := Clearance.move h hc p g hr r.fit.one r.upper W t (e.cubic (j+l)) i
  rw [smul_sub,scaled_density h r,scaled_density h r,map_sub,← hu y,← hu z,← map_sub,
    ← delta r j l hb h W hp h₀ V y z hz]
  exact Clearance.move h hc p g hr r.fit.one r.upper W y (e.shifted x hb hx l) i


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end

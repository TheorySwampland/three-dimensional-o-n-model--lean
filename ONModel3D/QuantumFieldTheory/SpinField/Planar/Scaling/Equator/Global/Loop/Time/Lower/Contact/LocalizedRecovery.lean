module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.FitInner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Layer

/-! Exterior locality on one physical plane gives inner recovery on the
actual moving disk and adjoining arm patches. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Set Real Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open Light (Patch Index)
open Light.Ultra Light.Recover

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}

/-- A physical localization estimate for a bounded open window is only
needed when a uniform lattice neighborhood of its sample belongs to the
measured patch. -/
theorem RecoveryOn.of_localized (hV : (V : Filter Index) ≤ Light.mesh U)
    (hm : PlanarLocal (planeNet N))
    (hLoc : ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) →
      ∃ W : H →ₗᵢ[ℂ] Space V Light.Wave.Layer, W Ω = vector V Light.Wave.state ∧
      ∀ {A : Set ℂ}, IsOpen A → Window A → ∀ P : Patch,
        (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : Index in V, ∀ a ∈ test t ω A p.1 p.2.1, ∀ b,
          ‖position (ω p.1) b - position (ω p.1) a‖ ≤ exp (t p.1)*δ → b ∈ P p.1 p.2.1) →
        Localized V W P (planeNet N A)) : RecoveryOn Ω (planeNet N) t U V := by
  intro ω hω s x hx L R hL hwL hR hwR hd
  obtain ⟨W,hΩ,hLoc⟩ := hLoc ω hω
  have hop : Disjoint R (ball 0 (exp s) ∪ L) := hd.mono subset_closure
    (union_subset_union ball_subset_closedBall subset_closure)
  apply strong_interior hm isOpen_ball hL hR hop
  intro D A B hD hA hB hDD hAL hBR
  let P := test t ω R
  let Q := joint t x ω L
  have hf := fit_inner (t := t) (ω := ω) hx hwL hwR hd
  have hf' : ∀ᶠ p : Index in V, Disjoint (P p.1 p.2.1) (Q p.1 p.2.1) ∧
      P p.1 p.2.1 ∪ Q p.1 p.2.1 ⊆ Plane.layer p.2.1 := by
    refine (Light.eventually_mesh.mpr ?_).filter_mono hV
    filter_upwards [hf] with i hi
    filter_upwards [hi] with n hn
    exact .of_forall fun _ => ⟨hn.2.1,Finset.union_subset hn.2.2.1 hn.2.2.2.2⟩
  obtain ⟨δ,hδ,hdτ⟩ := inner_margin (t := t) (ω := ω) hx hL hR hwL hwR hDD hAL hBR
  have hp : ∀ᶠ p : Index in V,
      (∀ a ∈ test t ω B p.1 p.2.1, ∀ b,
        ‖position (ω p.1) b - position (ω p.1) a‖ ≤ exp (t p.1)*δ → b ∈ P p.1 p.2.1) ∧
      (∀ a ∈ test t ω (D ∪ A) p.1 p.2.1, ∀ b,
        ‖position (ω p.1) b - position (ω p.1) a‖ ≤ exp (t p.1)*δ → b ∈ Q p.1 p.2.1) := by
    refine (Light.eventually_mesh.mpr ?_).filter_mono hV
    exact hdτ.mono fun i hi => .of_forall fun n => .of_forall fun _ => hi n
  have hwD : Window D := ⟨hD.measurableSet,isBounded_ball.subset (subset_closure.trans hDD)⟩
  have hwA : Window A := ⟨hA.measurableSet,hwL.bounded.subset (subset_closure.trans hAL)⟩
  have hwB : Window B := ⟨hB.measurableSet,hwR.bounded.subset (subset_closure.trans hBR)⟩
  have hwest := hLoc hB hwB P ⟨δ,hδ,hp.mono fun _ h => h.1⟩
  have heast : Localized V W (P.remove Q) (planeNet N (D ∪ A)) := by
    refine hLoc (hD.union hA) (hwD.union hwA) (P.remove Q) ⟨δ,hδ,?_⟩
    filter_upwards [hp,hf'] with p hh hp a ha b hb
    have hw := hh.2 a ha b hb
    exact Finset.mem_sdiff.mpr ⟨hw,fun h => Finset.disjoint_left.mp hp.1 h hw⟩
  have hStrong := Light.Recover.strong_mesh (hf'.mono fun _ h => h.2) hV hΩ hwest heast
  exact hStrong.mono le_rfl (PulseWord.Algebra.join_le.mpr ⟨planeNet_monotone N subset_union_left,
    planeNet_monotone N subset_union_right⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end

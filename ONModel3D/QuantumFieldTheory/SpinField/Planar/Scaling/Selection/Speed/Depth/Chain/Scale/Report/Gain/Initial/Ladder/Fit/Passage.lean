module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit.Window

/-! Pass a fixed tower of mixed tests to every late accepted
step of the actual masked chain. Only calibration at that step and
the following one is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open Critical Filter MeasureTheory NonGaussian Stress
open Meet.Restart
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (grouped combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Carrier.Tier (coarse Trail)
open Lookup.Single (Near)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {ψ : RealTest}
    {A J : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype J] {q r m : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d Δ ξ η s τ₀ : ℝ} {p : RealTest} {Q : FieldLaw 2} {c : Spacing}

/-- A fixed tower for a single calibrated pair, independent of the starting width. -/
def Passage (h : Tag.Fits ν ε f R e d) (ψ : RealTest) (Δ ξ η s τ₀ : ℝ)
    (m : ℕ) (K : Word (A × Tag.Bits) m → Law (A × Tag.Bits)) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (_ : Nonempty Z) (_ : MeasurableSpace Z)
    (_ : MeasurableSingletonClass Z) (H : Word (A × Tag.Bits) m → Law Z) (w : Trail Z),
    ∀ᶠ l : ℕ in atTop, ∀ P : Sensor (A × Tag.Bits) 0 l, Cell.Aligned q r l →
      Scales ν Δ s m l → Stair.Marked ν ψ e.val ξ τ₀ P Tag.mark (Tag.average P) →
      Near τ₀ P (Tag.ideal ν ψ f R h.continuous e ξ l) →
      Near τ₀ (coarse (grouped P m) K) (Tag.ideal ν ψ f R h.continuous e ξ (combine m l)) →
      w.Start (grouped P m) K H (η/2)

variable {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {g : J → RealTest} {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}

theorem Passage.runs (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hΔ : ConformalLaw Q Δ)
    (hc : (joint hν S p Q c).NeBot) (hs : 0 < s) (hm : 0 < m) (ha : Cell.Aligned q r m)
    (hu : Passage h ψ Δ ξ η s τ₀ m (Lookup.update ψ f g m ((width m:ℝ)^Δ) D 0))
    {θ τ t : ℝ} (hτ : τ ≤ τ₀)
    (u : Lookup.Rule hν hS h hψ ξ θ τ g m ((width m:ℝ)^Δ) t D)
    (hv : Lookup.LocalMatch hν hS h hψ ξ (min d (min τ θ)) g m ((width m:ℝ)^Δ) t D) :
    Runs hν hS p Q c h hψ ξ g m ((width m:ℝ)^Δ) t D η := by
  obtain ⟨Z,_,_,_,_,H,w,hw⟩ := hu
  refine ⟨Scales ν Δ s m,scales_joint hν hS hp hQ hΔ hc hs m,Z,_,_,_,_,H,w,fun L => ?_⟩
  filter_upwards [(radius_top hm L).eventually hw,aligned_radius ha L] with i hi hl hs' hi'
  let z := (width m:ℝ)^Δ
  let V := accepted ν g m z t L
  let P := Lookup.masked hν hS h hψ V ξ g m z D L
  have hmin : min d (min τ θ) ≤ τ₀ :=
    (min_le_right _ _).trans ((min_le_left _ _).trans hτ)
  have hcal := u.calibrated L V (fun _ h' => h') i
  have hmark := (Tag.ideal_calibrated ν ψ f R h.continuous e ξ _).marked hcal.1
    ((hcal.2.global 0).trans hmin)
  have hnext : Near τ₀ (P (i+1))
      (Tag.ideal ν ψ f R h.continuous e ξ (radius m L (i+1))) :=
    Near.mono (hv L V (fun _ h' => h') (i+1)) hmin
  have he : P (i+1) = coarse (grouped (P i) m) (Lookup.update ψ f g m z D 0) := by
    have hh : P (i+1) = (Recovery.Layer.Band.Tree.one (P i) m
        (Meet.Terminal.rule (Lookup.interior ψ f g m z D))).output := ite_eq_left hi'
    rw [hh,Lookup.rule]
    rfl
  rw [he] at hnext
  rw [Lookup.rule]
  exact hi (P i) hl hs' hmark (Near.mono (hv L V (fun _ h' => h') i) hmin) hnext

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Read

/-! A measured detector transports the original velocities to stationary speeds. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period Reference
open Magnetic.Germ (specialize sample)
open Magnetic.Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Measured Module
open Separated (along speed)
open Filter
open scoped Matrix Topology

open Change (array array_read)
open Magnetic.Germ (variation formal)
variable {M n : ℕ}
variable {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    {s : F.Solvable τ N r o V}
    {Z I : Fin r → MvPowerSeries (Fin r) ℝ} {X : Family → MvPowerSeries (Fin r) ℝ}
    {W : Matrix (Fin r) (Fin r) (Separated.Quotient Z M)}
    {η β : Wide} {x : (Fin r → ℝ) → Table.Map F.Tone}

private theorem action_three {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (φ : R →+* S) (A W L : Matrix ι ι R) (v u : ι → S) (h : φ.mapMatrix L *ᵥ v = u) :
    φ.mapMatrix ((A*W)*L) *ᵥ v = φ.mapMatrix A *ᵥ (φ.mapMatrix W *ᵥ u) := by
  rw [Letter.Period.Mark.action,h,Letter.Period.Mark.action]

set_option maxHeartbeats 3000000 in
theorem Bare.tracks (h : Bare s Z I X M W) (hz : ∀ i, constantCoeff (Z i) = 0)
    (hη : 0 < η.val) (hβ : η.val < β.val) (hw : β.val ≤ 1/10)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o η.width)
    (ht : ∀ t, sample Z M (fun z => x z t) = reduce Z M (scaled F X η.val t))
    {D : Table.Map F.Tone → Fin r → ℝ}
    (hd : AnalyticAt ℝ D (F.slice o β.width)) (hD : Reads Z o X β D)
    {L : Matrix (Fin r) (Fin r) (Separated.Quotient Z M)}
    (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n)
    (hI : (along hn ψ).mapMatrix L *ᵥ speed ψ = fun i => Measured.euler n (specialize ψ (I i))) :
    (along hn ψ).mapMatrix ((array Z M (probeAt s η β D ∘ x) * W) * L) *ᵥ speed ψ = speed ψ := by
  let y := F.widen η.val β.val ∘ x
  have hy : AnalyticAt ℝ y 0 := ((F.widen η.val β.val).analyticAt _).comp hx
  have hy₀ : y 0 = F.slice o β.width := by
    rw [show y 0 = F.widen η.val β.val (x 0) from rfl,h₀,F.slice_widen s.steady η β hβ.le]
  have hu := larger hx hβ.le ht
  have hh := hD M y hy hy₀ hu
  have hd' : AnalyticAt ℝ D (y 0) := by rw [hy₀]; exact hd
  have hraw := h.probe_speed (x := x) (y := y) (D := D) (η := η) (β := β)
    hz hη hβ hw hx h₀ ht hy hu hd' hh hn ψ
  let A := array Z M (probeAt s η β D ∘ x)
  let u := fun i => Measured.euler n (specialize ψ (I i))
  have he : (along hn ψ).mapMatrix A *ᵥ ((along hn ψ).mapMatrix W *ᵥ u) = speed ψ := by
    unfold A probeAt
    exact hraw
  have ht' := action_three (ι := Fin r) (R := Separated.Quotient Z M) (S := Jet ℂ n)
    (along hn ψ) A W L (speed ψ) u hI
  exact ht'.trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

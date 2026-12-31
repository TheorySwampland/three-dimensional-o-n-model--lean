module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Dual

/-! Pull the detector identity back along the short projection.
All speeds are expressed in the actual stationary coordinates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period
open Magnetic.Germ (sample)
open Magnetic.Print (scaled)
open Change (array)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)

variable {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [Nonempty τ]
    {σ₁ σ₂ : Type} [Fintype σ₁] [MeasurableSpace σ₁] [DiscreteMeasurableSpace σ₁]
    [Fintype σ₂] [MeasurableSpace σ₂] [DiscreteMeasurableSpace σ₂]
    {N : Tuning κ} {U : Tuning τ} {V W : Family → ℝ}
    {F : Frame κ} {H : Frame τ} {o : F.Tables} {p : H.Tables} {r : ℕ}

variable {s : F.Solvable σ₁ N r o V} {t : H.Solvable σ₂ U r p W}
    {Z I : Fin r → MvPowerSeries (Fin r) ℝ} {hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0}
    {D : ∀ M, Matrix (Fin r) (Fin r) (Separated.Quotient Z M)}
    {X Y : Family → MvPowerSeries (Fin r) ℝ} {w b : Wide} {l : ℕ}
    {C : Space F H → (Fin r → ℝ) →L[ℝ] Fin r → ℝ}
    (a : Match s t hz I D X Y w l C)

open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)
open Separated (along speed)
open Magnetic.Germ (specialize)
open scoped Matrix

theorem coordinates {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    (Pi.basisFun ℝ ι).equivFunL x = x := by
  change (Pi.basisFun ℝ ι).equivFun x = x
  rw [Pi.basisFun_equivFun]
  rfl

set_option maxHeartbeats 1200000 in
theorem Match.velocity (hb : 0 < b.val) (hu : b.val < w.val) (hw : w.val ≤ 1/10)
    {g : Table.Map F.Tone → Fin r → ℝ}
    (hg : AnalyticAt ℝ g (F.slice o w.width)) (hr : Reads Z o X w g)
    {M : ℕ} {x : (Fin r → ℝ) → Space F H}
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = base F H o p b.val)
    (ht : ∀ i, sample Z M (fun z => x z i) =
      reduce Z M (Sum.elim (scaled F X b.val) (scaled H Y b.val) i))
    {L : Matrix (Fin r) (Fin r) (Separated.Quotient Z M)}
    {n : ℕ} (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n)
    (hI : (along hn ψ).mapMatrix L *ᵥ speed ψ =
      fun i => Measured.euler n (specialize ψ (I i))) :
    let P := Joint.probe H s b w g
    (along hn ψ).mapMatrix
      ((array Z M (forward (Pi.basisFun ℝ (Fin r)) (P ∘ x)) * (a.first M).val) * L) *ᵥ speed ψ =
        speed ψ := by
  intro P
  have h₁ : (Joint.left ∘ x) 0 = F.slice o b.width := by
    rw [Function.comp_apply,h₀,base,left_pair]
    rfl
  have he : forward (Pi.basisFun ℝ (Fin r)) (P ∘ x) = probeAt s b w g ∘ Joint.left ∘ x := by
    funext z
    refine ContinuousLinearMap.ext fun y => ?_
    exact coordinates _
  rw [he]
  exact (a.left M).tracks hz hb hu hw ((Joint.left.analyticAt _).comp hx) h₁
    (components ht).1 hg hr hn ψ hI

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

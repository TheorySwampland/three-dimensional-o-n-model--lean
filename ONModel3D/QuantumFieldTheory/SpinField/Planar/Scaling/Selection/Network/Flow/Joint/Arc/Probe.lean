module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Relation

/-! Apply the scalar chain rule to a detector on the upper slice.
Its measured coordinates are the stationary parameters, so its
differential applied to the insertion recovers every Euler speed. -/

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

set_option maxHeartbeats 1400000 in
theorem Bare.probe_speed (h : Bare s Z I X M W) (hz : ∀ i, constantCoeff (Z i) = 0)
    (hη : 0 < η.val) (hβ : η.val < β.val) (hw : β.val ≤ 1/10)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o η.width)
    (ht : ∀ t, sample Z M (fun z => x z t) = reduce Z M (scaled F X η.val t))
    {y : (Fin r → ℝ) → Table.Map F.Tone} (hy : AnalyticAt ℝ y 0)
    (hu : ∀ t, sample Z M (fun z => y z t) = reduce Z M (scaled F X β.val t))
    {D : Table.Map F.Tone → Fin r → ℝ} (hd : AnalyticAt ℝ D (y 0))
    (hD : ∀ i, sample Z M (fun z => D (y z) i) = reduce Z M (MvPowerSeries.X i))
    (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n) :
    let P := fun z => (fderiv ℝ D (y z)).comp (s.flow η.val β.val (x z))
    (along hn ψ).mapMatrix (array Z M P) *ᵥ
      ((along hn ψ).mapMatrix W *ᵥ fun i => Measured.euler n (specialize ψ (I i))) = speed ψ := by
  intro P
  let g (i : Fin r) (z) := s.flow η.val β.val (x z) (Pi.single i 1)
  have hg (i) : AnalyticAt ℝ (g i) 0 :=
    analytic_apply ((flow_analytic s hβ).comp_of_eq hx h₀) analyticAt_const
  let v := (along hn ψ).mapMatrix W *ᵥ fun i => Measured.euler n (specialize ψ (I i))
  have he (t : F.Tone) : Measured.euler n (specialize ψ (formal (Table.eval t ∘ y))) =
      ∑ i, specialize ψ (formal (Table.eval t ∘ g i)) * v i := by
    have hh : specialize ψ (formal (Table.eval t ∘ y)) = specialize ψ (scaled F X β.val t) :=
      congrArg (along hn ψ) (hu t)
    rw [hh]
    exact h.euler hz hη hβ hw hx h₀ ht t hn ψ
  have hS : ∀ z : Table.Map F.Tone, (∀ t, Table.eval t z = 0) → z = 0 :=
    fun _ h => Table.ext h
  funext i
  let f := (ContinuousLinearMap.proj i : (Fin r → ℝ) →L[ℝ] ℝ)
  have hv := variation hS hy hg ((f.analyticAt _).comp hd) hz hn ψ he
  have hi : specialize ψ (formal ((f ∘ D) ∘ y)) = position ψ i :=
    congrArg (along hn ψ) (hD i)
  rw [hi] at hv
  refine Eq.trans ?_ hv.symm
  change ∑ j, along hn ψ (array Z M P i j) * v j = _
  refine Finset.sum_congr rfl fun j _ => congrArg (· * v j) ?_
  rw [array_read]
  change _ = along hn ψ (sample Z M (fun z => fderiv ℝ (f ∘ D) (y z) (g j z)))
  apply congrArg (along hn ψ)
  apply Slot.Grid.congr
  filter_upwards [hy.continuousAt.eventually hd.eventually_analyticAt] with z hz'
  rw [fderiv_comp _ f.differentiableAt hz'.differentiableAt,f.fderiv]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

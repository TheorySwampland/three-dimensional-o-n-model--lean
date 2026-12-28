module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Sweep.Rigid

/-!
# The passive rotation represented by an actual stress sweep

Insert the measured stress at the origin and the exterior label at unit
height. The shell size is fixed before the magnetic splitting width is
sent to zero. Empty charge identifies the resulting value for any
isolating test.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_vanishing)
open Shell.Visitor (Schedule physical width Compatible)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {m : ℕ} {u t : ℝ} {q : Fin 3 × Fin 3}

open Sweep (Face OnPairs)
open WardFlux.Single (Killing)

variable {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {σ : Fin 2 → ι} {κ τ : Face → ι} {y : ι} {θ : ι → ι}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ}

/-- Given the action of the surrounding tensor on magnetic pairs, produce
the physical sweep of the paired stress label in the same limit. -/
theorem Matched.sweep (hm : Matched ν z Δ B n R)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hj : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hτ : ∀ q, (Y (τ q)).X = (PointSource.stress hn hs (Insertion.pair q)).X)
    (hd : ∀ c, (Y (κ c)).Degree 3) (he : Empty H κ)
    (hV : ContDiff ℝ ∞ V) (hK : Killing V) (hv : ∀ t : ℝ, 0 < t → ∀ x, V (t • x) = t • V x)
    (hp : OnPairs ν z Δ Y H κ σ y V) (hg : Isolates Sweep.exterior 0 g) (q : Face) :
    ∃ P : Class.Sweep ν z Δ B (Y y), charge H κ ![τ q,y] Sweep.exterior V g = P.value := by
  let r : ℝ := 1/32
  have hr : 0 < r := by norm_num [r]
  have hr' : r < 1/16 := by norm_num [r]
  have ha := (Charge.weight_continuous hV.continuous).continuousOn (s := Visitor.unitShell)
  have hw := Sweep.window_isolates hr hr'
  let P : Class.Sweep ν z Δ B (Y y) := {
    contour := Sweep.grid hn hr hr' hd ha
    test := Sweep.test q
    unit := Sweep.unit q
    stress := PointSource.stress hn hs (Sweep.test q)
    cubic := Compact.Active.stress_degree hn hs (Sweep.unit q).1
    agrees := hm.near hν hS h ht hn hs (Sweep.unit q).1
    rigid := Sweep.rigid hp hn hj hr hr' hd hV hv hσ B q
    value := charge H κ ![τ q,y] Sweep.exterior V (Visitor.Global.window 0 hr)
    limit := Sweep.test_limit hn hj hr hr' hd hV hv hs hτ q y }
  exact ⟨P, he.congr hj _ Sweep.exterior_inj hV hK hg.smooth hg.compact hg.flat
    hw.smooth hw.compact (hg.agree hw)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end

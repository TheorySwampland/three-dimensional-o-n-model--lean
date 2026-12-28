module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial.Maximum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Maximum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Witness

/-! On the admissible sensor ball the observed one-bond density
is bounded. This is a fixed-scale fact and does not consume any
of the power allowed for the trial itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial

open Critical Heat Filter NonGaussian Set
open QFTInfra.Foundation (Point)
open Reheat (profile)
open scoped Topology

abbrev Region (N : ℕ) := {z : Point 2 // ‖z‖ ≤ N+3}

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {t : ℝ} {u : ℕ → ℕ}
    {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P}
    {E : SingleBond} {Δ e κ B s ε : ℝ} {N j : ℕ}
    (he : Insertion h E) (hf : Consistent ν S p Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hr : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e) (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P))

def observe (hs : Far N s) (x : Table N s) (z : Region N) : Marking ν t u :=
  let hT := hr.tendsto_T hν hp
  let d := (x.sensor he hs z.val z.property).data hf hν hS hp hT hr hd ht hz
  d.marking hν hS hp hT ht hg

theorem reading (hs : Far N s) (x : Table N s) :
    ∃ A, ∀ z, |(observe he hf hν hS hp hr hd ht hz hg hs x z).value| ≤ A := by
  have h₀ : ‖(0 : Point 2)‖ ≤ N+3 := by rw [norm_zero]; positivity
  have hm := (x.sensor he hs 0 h₀).moving
  let W := Metric.closedBall (0 : Point 2) ((N:ℝ)+3)
  have hw : ContinuousOn (fun z => |Sensor.density h (x.left,x.right) 0 z|) W := by
    have hc : Continuous (fun z : Point 2 => ((0:ℝ),z)) :=
      continuous_const.prodMk continuous_id
    refine (hm.continuous.comp hc.continuousOn ?_).abs
    intro z hz'
    exact ⟨le_rfl,(x.sensor he hs z (by simpa [W] using hz')).inside⟩
  obtain ⟨A,hA⟩ := ((isCompact_closedBall _ _).image_of_continuousOn hw).bddAbove
  exact ⟨A,fun z => hA ⟨z.val,by simpa [W] using z.property,rfl⟩⟩

theorem choose (hs : Far N s) (x : Table N s) (h₁ : 1 ≤ s) (hB : 0 ≤ B)
    (hj : 1 ≤ j) (hε : 0 < ε) (κ : ℝ) :
    let good := Realized (observe he hf hν hS hp hr hd ht hz hg hs x) (localClass P κ j s) s B
    ∃ L, good L ∧ ∀ v, good v → |v| ≤ |L| + ε := by
  have : Nonempty (Region N) := ⟨0,by rw [norm_zero]; positivity⟩
  obtain ⟨A,hA⟩ := reading he hf hν hS hp hr hd ht hz hg hs x
  obtain ⟨a⟩ := Arrangement.nonempty h₁ hj
  obtain ⟨w,hw,hm⟩ := maximum_localClass hν hS hp h (hr.tendsto_T hν hp)
    ht.le hg hs.positive κ ⟨a⟩
  apply select h₁ hB ⟨w,hw⟩ hA (R := |w|) _ hε
  rintro _ ⟨b,rfl⟩
  exact hm b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial

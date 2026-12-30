module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Improve
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start

/-! Realized right chains provide all translated comparison windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp log)
open Reverse (normAt lift center predict Test)
open NonGaussian Filter Asymptotics
open Meet (PositiveScale depth)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (History Readout offset offset_zero offset_room
  margin margin_pos growing charge_right shield depth_room Trends)

universe u

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {U : Channel (width m) A}
    {σ : Type} {F : Filter σ} {K S : σ → ℕ} {q : σ → ℕ → Letters A}
    {V : σ → ℕ → ∀ r, Word A r → ℝ} {G : ∀ s, ℕ → Reverse.Row A (S s)} {y : σ → ℝ}
    {hh : ∀ s j, Homogeneous (q s j)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {k L a₀ a R W : ℕ} {d κ ε η γ ω γ₀ T B : ℝ}
variable {hc : Meet.Mixing.Interior U} {L' : ℕ}

theorem windows (hq : ∀ s j, Lower (q s j) κ)
    (hr : ∀ᶠ s in F, ∀ j ≤ 2*K s, Temporal.Realized ν hc (q s j) ε L (2*K s-j))
    (hp : ∀ᶠ s in F, ∀ j < 2*K s, U.push (q s j) = q s (j+1)) :
    Windows F ν hc q κ ε L K := by
  unfold Windows
  filter_upwards [hr,hp] with s hr hp j t hjt
  refine ⟨fun i => hq _ _,fun i => hq _ _,fun i hi => ?_,
    fun i _ => Chain.Scale.Report.distance_le_one _ _ _ _,?_,fun i hi => ?_⟩
  · exact ⟨hp _ (by omega),hp _ (by omega)⟩
  · have h := hr j (by omega)
    exact ⟨h.1,fun i hi => h.2 i (by omega)⟩
  exact (hr (j+i) (by omega)).2 0 (by omega)

theorem Windows.lower (w : Windows F ν hc q κ ε L K) (hL : L' ≤ L) :
    Windows F ν hc q κ ε L' K :=
  w.mono fun _ h j t hj => Feedback.interval_lower (h j t hj) hL

theorem Windows.near (w : Windows F ν hc q κ ε L K) (hy : PositiveScale F y)
    (hg : Tendsto K F atTop) (hK : K = depth y R) (hW : 2*(W+1) ≤ R) :
    ∀ t : ℤ, ∀ᶠ s in F, ∃ (p : ℕ → Letters A) (b a : ℕ) (δ : ℝ),
      Interval ν hc κ ε L (depth y W s) b a δ p (fun j => q s (offset K t s+j)) := by
  have ht : ∀ᶠ s in F, 2*depth y W s ≤ K s := by rw [hK]; exact separate hy hW
  intro t
  filter_upwards [w,(offset_room hg ht t).2] with s hw hs
  exact ⟨_,_,_,_,hw _ _ hs.2.2.2.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior

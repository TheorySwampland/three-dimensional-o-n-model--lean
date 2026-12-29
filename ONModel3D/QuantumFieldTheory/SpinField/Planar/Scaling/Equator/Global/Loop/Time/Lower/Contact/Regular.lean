module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Probes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Index
public import UniqueCFT.Entropy.Contact.Regular
import Mathlib.Tactic.Positivity

/-! One countable set of exceptional radii suffices for every moving disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Contact

open Filter MeasureTheory Set Real StatisticalMechanics Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t x : ℕ → ℝ}
  {U : Ultrafilter ℕ} {s u v : ℝ} {e : ℝ → ℝ}

open PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}

theorem Probes.diskFinite (hp : Probes Ω M t U) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal M) (ht : Tendsto t U atTop) : DiskFinite Ω M := by
  intro r R hR
  have hw := hR.window
  obtain ⟨a,b,hi⟩ := hR.inside
  have hd : Disjoint R (ball (0:ℂ) r) :=
    Set.disjoint_left.mpr fun _ hz hh => (hi (subset_closure hz)).2 (ball_subset_closedBall hh)
  have h₁ := hp.finite (s := log r) hΩ ht hR.open_set hw (a := a) (b := b)
    (by rwa [exp_log hR.pos])
  rw [exp_log hR.pos] at h₁
  exact h₁.swap hΩ (hm.locality hd)

/-- The exceptional set is independent of the arm lengths, their
interior probes, the lattice placement and the moving radii. -/
theorem Probes.regular (hp : Probes Ω M t U) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal M) (ht : Tendsto t U atTop) :
    ∀ᵐ s : ℝ, RegularRadius Ω M (exp s) := by
  have h := (hp.diskFinite hΩ hm ht).countable_exception hΩ hm.isotone
  exact ae_iff.mpr ((h.preimage exp_injective).measure_zero volume)

theorem Probes.detected (hp : Probes Ω M t U) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal M) (ht : Tendsto t U atTop)
    (hs : RegularRadius Ω M (exp s)) (hx : Tendsto x U (𝓝 s))
    (hu : 0 < u) (hv : 0 < v) : Detected Ω M t x U s u v := by
  intro ω hω L R hl ho _
  have hR : IsOpen (rightArm (exp s) (v*exp s)) := by
    rw [← rightAt_zero]
    exact isOpen_rightAt _ _ _
  obtain ⟨p,hp₁,hp₂⟩ := index hR hl.right.bounded.isCompact_closure hl.right_inside
  obtain ⟨T,hT,ht₁,ht₂,hreg⟩ := hs.exists_probe hΩ hm.isotone (hp.diskFinite hΩ hm ht)
    (exp_pos _) hp₂
  have hw : Sweep.Window T :=
    ⟨hT.measurableSet, (window_openWing _ _ _).bounded.subset (subset_closure.trans ht₂)⟩
  have hprobe : ArmProbe (exp s) (u*exp s) (v*exp s) L T :=
    ⟨hl.left,hw,hl.left_inside,ht₂⟩
  have hd : Disjoint (closure T) (closedBall 0 (exp s)) :=
    Set.disjoint_left.mpr fun _ hz hh => (ht₂ hz).2 hh
  have hd' : Disjoint (closure L) (closure T) :=
    (left_right_disjoint _ (mul_pos hu (exp_pos _)).le
      (mul_pos hv (exp_pos _)).le).mono hl.left_inside ht₂
  refine ⟨T,hT,subset_closure.trans (hp₁.trans ht₁),hprobe,
    fit t ω hx hu hv hprobe,
    hp.inner ω hω hx ho hl.left hT hw (disjoint_union_right.mpr ⟨hd,hd'.symm⟩),
    hp.finite hΩ ht hT hw ht₂,?_⟩
  intro y hy
  rw [mutual_swap hΩ (hm.locality (hd.mono subset_closure ball_subset_closedBall))] at hy
  obtain ⟨r,Q,hq,hq',hQ,hy'⟩ := hreg _ hy
  have hW := hQ.window
  obtain ⟨a,b,hi⟩ := hQ.inside
  exact hp.outer ω hω hx hT hw hQ.open_set hW hq hq'
    (Set.disjoint_left.mpr fun _ hz hh => (hi hz).2 hh) y hy'

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end

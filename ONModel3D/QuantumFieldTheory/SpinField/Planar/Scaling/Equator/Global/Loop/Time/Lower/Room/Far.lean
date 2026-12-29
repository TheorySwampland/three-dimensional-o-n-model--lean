module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Bounded

/-! Exhaustion of the unbounded positive partner with the lower reading held fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Room

open Set Real Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)
open Arm.Slot.Step.Jump
open StatisticalMechanics
open NonGaussian (betaChi)
open scoped Pointwise

open MeasureTheory Metric PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (above rectangle open_rectangle bounded_rectangle)
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy.Pulse (planeNet)
open Isolated (ExteriorFinite)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {M : Set ℂ → VonNeumannAlgebra H}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {W D w h K : ℝ} {X Y B C : Set ℂ}

open UniqueCFT.Geometry.Pulse (closure_rectangle)

theorem top_closure (hw : 0 < W) (hd : 0 < D) :
    Flat.top W D ⊆ closure (rectangle (-W) W D) := by
  rw [closure_rectangle (neg_lt_self hw) hd]
  rintro z ⟨⟨hx,hy⟩,h₀⟩
  exact ⟨abs_le.mp hx.le, h₀, (abs_le.mp hy.le).2⟩

theorem far [TopologicalSpace.SeparableSpace H] (hν : IsFreeBoundaryState betaChi ν)
    (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal (planeNet N)) (hp : Pairs Ω (planeNet N) t V)
    (he : Enlargement Ω (planeNet N) t V)
    (hw : w ≤ W) (hh : h ≤ D) (hW : 0 < W) (hD : 0 < D)
    (hk : ∀ᶠ N : ℝ in atTop,
      Flat.one (Plane.entropy ν) (N*W) (N*D) (N*w) (N*h) ≤ K)
    (hx : IsOpen X) (hX : Sweep.Window X) (hy : IsOpen Y) (hY : Sweep.Window Y)
    (hi : X ⊆ Flat.bar w h) (hxy : closure X ⊆ Y)
    (hsub : Y ⊆ rectangle (-W) W D) (hj : closure Y ⊆ C) (hc : closure C ⊆ above 0)
    (hf : FiniteInfo Ω (planeNet N Y) (planeNet N C).commutant) :
    mutualInfo Ω (planeNet N X) (planeNet N (closure (rectangle (-W) W D))ᶜ) -
      mutualInfo Ω (planeNet N Y) (planeNet N C).commutant ≤ K := by
  let P := rectangle (-W) W D
  let E := (closure P)ᶜ
  have hE : IsOpen E := isClosed_closure.isOpen_compl
  have hdis : Disjoint (closure X) (closure E) := by
    have h' : closure E ⊆ Pᶜ :=
      closure_minimal (compl_subset_compl.mpr subset_closure)
        (show IsOpen P from open_rectangle (-W) W D).isClosed_compl
    exact disjoint_compl_right.mono (hxy.trans hsub) h'
  have hfin := hp.unbounded hV ht hΩ hm hx hX hE hdis
  let F : ℕ → Set ℂ := fun n => E ∩ ball 0 n
  have hF : Monotone F :=
    fun _ _ h => inter_subset_inter_right _ (ball_subset_ball (Nat.cast_le.mpr h))
  have ho (n : ℕ) : IsOpen (F n) := hE.inter isOpen_ball
  have hu : ⋃ n, F n = E := by
    simp only [F,← inter_iUnion, iUnion_ball_nat,inter_univ]
  have hi' := (Isolated.planeNet_openLimit N).inner hm.isotone hF ho hu Ω
  apply le_of_tendsto' ((hfin.tendsto_inner hΩ hi').sub_const _)
  intro n
  exact bounded hν ht hV hΩ hm hp he hw hh hk hx hX hy hY (ho n)
    ⟨(ho n).measurableSet, isBounded_ball.subset inter_subset_right⟩ hi
    (disjoint_compl_left.mono inter_subset_left (top_closure hW hD))
    (hdis.mono_right (closure_mono inter_subset_left)) hxy hj hc hf

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Orthogonal

/-! Transfer the projection identity from a finite channel to the
actual joint law of spins and all white reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites coord coord_cont)
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Channel (Data)
open Ramp.White (Sample On Tag)

variable {Λ : Finset Site} {K : Type} [Fintype K]
    {A : Channel ↥Λ K} {X : ℝ} {D : Finset Tag}
    (l : Layout A X D) (σ : SpinConfiguration 2) (S : Finset Site) (i : Fin 2) (x : ↥Λ)
local notation "G" => freeGraph betaChi_pos.le Λ
local notation "T" => observedSites Λ S
local notation "μ" => Ramp.White.law (volumeLaw betaChi Λ 0 σ) X

def projected (p : Sample) := A.value G T (coord i x) (l.project p)

theorem projected_measurable : Measurable (projected l S i x) :=
  (A.forecast_cont G T (coord_cont i x)).measurable.comp l.project_meas

theorem projected_bound (p : Sample) : |projected l S i x p| ≤ 1 :=
  A.forecast_bound G T _ _ (Channel.coord_bound i x)

theorem value_pins (A : Channel ↥Λ K) : UsesPins T (A.value G T (coord i x)) :=
  fun ξ η y => (A.forecast_splice G T ξ y (coord i x) η).symm

theorem projected_estimate (k : ℕ) :
    (∫ p, projected l S i x p ^ k ∂μ) = A.estimate G T (coord i x) k :=
  l.integral_project σ betaChi_pos.le (F := fun p => A.value G T (coord i x) p ^ k)
    ((A.forecast_cont G T (coord_cont i x)).pow k).measurable
    (fun ξ η y => congrArg (· ^ k) (value_pins S i x A ξ η y))

theorem projected_test (hs : S ⊆ Λ) {m : Sample → ℝ} (ho : On S D m)
    (hm : Measurable m) (hc : ∀ y, Continuous fun ξ => m (ξ,y)) {M : ℝ} (hb : ∀ p, |m p| ≤ M) :
    (∫ p, m p * coord i x.val p.1 ∂μ) =
      ∫ p, m p * projected l S i x p ∂μ := by
  let u := m ∘ l.write
  have hu := l.pull_pins hs ho
  have hv : Measurable u := hm.comp l.write_meas
  have hh : ∀ y, Continuous fun ξ => u (ξ,y) :=
    fun y => (hc (l.write (fun _ => XY.aligned 0,y)).2).comp (continuous_fill Λ XY.aligned)
  have he : m = fun p => u (l.project p) := funext fun p => (l.write_project hs ho p).symm
  let F := fun p : Data ↥Λ K => u p * coord i x p.1
  let H := fun p : Data ↥Λ K => u p * A.value G T (coord i x) p
  have hf : UsesPins (observedSites Λ Λ) F := by
    intro ξ η y
    rw [show splice (observedSites Λ Λ) η ξ = ξ by funext j; simp [splice,j.property]]
  have hh' : UsesPins T H := fun ξ η y => congrArg₂ (· * ·) (hu ξ η y) (value_pins S i x A ξ η y)
  have hF : Measurable F := hv.mul ((coord_cont i x).measurable.comp measurable_fst)
  have hH : Measurable H := hv.mul (A.forecast_cont G T (coord_cont i x)).measurable
  rw [he]
  refine (l.integral_project σ betaChi_pos.le hF hf).trans
    (Eq.trans ?_ (l.integral_project σ betaChi_pos.le hH hh').symm)
  rw [show observedSites Λ Λ = Finset.univ by ext j; simp [j.property]]
  exact replace_value A G T hu hv (fun p => hb _) hh (coord_cont i x) (Channel.coord_bound i x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative
end

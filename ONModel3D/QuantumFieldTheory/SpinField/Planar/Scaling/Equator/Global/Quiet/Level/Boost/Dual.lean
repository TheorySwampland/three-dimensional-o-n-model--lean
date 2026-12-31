module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Notch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long
public import UniqueCFT.Conformal.Pressure.ThinDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One finite vacuum test proves duality for every sufficiently
thin roof in a fixed interval. The width threshold is independent
of the number and slopes of its pieces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Loop.Time
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Thin (Advance)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : H} {V U : Motion H} {A B : Set ℂ}
    {τ : ℕ → ℝ} {ℱ : Filter Light.Index}

local notation "𝓜" => planeNet G.net

open Filter MeasureTheory StatisticalMechanics NonGaussian
open UniqueCFT.Geometry.Pulse (rectangle open_rectangle bounded_rectangle)
open UniqueCFT.Entropy
open UniqueCFT.Entropy.Notch (opening)
open Arm.Slot.Step.Jump
open scoped Topology

def Clears (G : Ground H) (h : ℝ) : Prop :=
  ∀ f : Profile, Roof f → opening f ⊆ rectangle (-4) 4 h → Corner.Thin.Removed G f

theorem Cover.place {f : Profile} (d : Cover c a r h f)
    (hc : c ∈ Icc (3/2:ℝ) (5/2)) (ha : a+r ≤ 1/8) :
    opening f ⊆ rectangle (-4) 4 h := by
  intro z hz
  have hi := d.inside hz
  obtain ⟨hl,hu⟩ := abs_lt.mp hi.1
  exact ⟨⟨by linarith only [hl,hc.1,ha],by linarith only [hu,hc.2,ha]⟩,hi.2⟩

theorem clear [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ ℱ)
    (hh : h ≤ 1) (he : Corner.Thin.fee G 4 5 h ≠ ⊤) : Clears G h := by
  intro f hf hf'
  have hi : rectangle (-4) 4 h ⊆ rectangle (-5) 5 5 := by
    intro z hz
    exact ⟨⟨by linarith only [hz.1.1],by linarith only [hz.1.2]⟩,
      hz.2.1,by linarith only [hh,hz.2.2]⟩
  have hl : 𝓜 (Flat.bottom 5 5) ≤ (𝓜 (above 0)).commutant := by
    rw [Notch.half_dual q.motion]
    exact q.planar.isotone (fun _ hz => hz.2)
  have ho : Apart (𝓜 (above 0)).commutant (𝓜 (opening f)) :=
    anti (q.planar.isotone inter_subset_left)
  have ho' : Apart (𝓜 (rectangle (-5) 5 5)).commutant (𝓜 (opening f)) :=
    anti (q.planar.isotone (hf'.trans hi))
  have hu : f 0 ≤ 1 := by
    refine le_of_not_gt fun hn => ?_
    have hr := hf' (show (⟨0,1⟩ : ℂ) ∈ opening f from ⟨show (0:ℝ) < 1 from one_pos,hn⟩)
    exact (show 1 < h from hr.2.2).not_ge hh
  refine Notch.Choice.dual q.covariant q.unit q.planar
    (Lower.Scale.removable q.rigid q.horizontal) q.outer hf (O := rectangle (-5) 5 5)
    ⟨open_rectangle _ _ _,bounded_rectangle _ _ _,(fun _ hz => hz.2.1),
      hf'.trans hi,⟨⟨0,2⟩,?_,?_⟩,?_⟩
  · norm_num [rectangle]
  · change f 0-0 < 2
    linarith only [hu]
  exact ne_top_of_le_ne_top he ((chargeAt_le_of_interval q.unit hl le_rfl ho ho').trans
    (chargeAt_mono _ _ _ (q.planar.isotone hf')))

theorem clears [TopologicalSpace.SeparableSpace H] [ℱ.NeBot] {U : Ultrafilter ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (q : Lower.Source G τ ℱ)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto τ U atTop) (hℱ : ℱ ≤ Light.mesh U) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Clears G h := by
  obtain ⟨C,_,he⟩ := Corner.Thin.box_power q hν ht hℱ
    (by norm_num : (0:ℝ) < 4) (by norm_num : (4:ℝ) < 5) (by norm_num : (0:ℝ) < 1)
  filter_upwards [he,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with h hm hh
  exact clear q (show h < 1 from hh).le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end

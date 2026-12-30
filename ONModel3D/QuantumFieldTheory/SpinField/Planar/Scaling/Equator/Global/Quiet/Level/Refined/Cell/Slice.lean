module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Caps
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! Simultaneous relative closure on a latitude. The finite list of
arcs used by the readings can be enlarged to any countable list,
including all shifted copies used to symmetrize the angular grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Loop.Time Filter
open Physical (thickness hull core Nested)

variable {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index} {κ s : ℝ}

open UniqueCFT.Entropy.Sweep (PlanarMap magnify)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant conjugate_inv)
open scoped Pointwise

variable {Ω : H}

open MeasureTheory Real
open Latitude (belt widths widths_sin sin_pos_belt)

theorem strict_ratio {θ : ℝ} (ht : θ ∈ belt) :
    StrictAntiOn (fun r => Loop.Ratio.radius (θ,r)) widths := by
  have hw : widths ⊆ Icc (-(π/2)) (π/2) := by
    intro r hr
    exact ⟨by linarith only [hr.1,pi_gt_three],by linarith only [hr.2,pi_gt_three]⟩
  intro r hr s hs h
  have he := strictMonoOn_sin (hw hr) (hw hs) h
  dsimp only [Loop.Ratio.radius]
  linarith only [((div_lt_div_iff₀ (widths_sin hs) (widths_sin hr)).mpr
    (mul_lt_mul_of_pos_left he (sin_pos_belt ht)))]

theorem avoid {J : Set ℝ} (h : J.Countable) (θ : ℝ) :
    ∀ᵐ r : ℝ, (θ,r) ∈ Loop.patch → Loop.Ratio.radius (θ,r) ∉ J := by
  by_cases ht : θ ∈ belt
  · let D := {r ∈ widths | Loop.Ratio.radius (θ,r) ∈ J}
    have hm : MapsTo (fun r => Loop.Ratio.radius (θ,r)) D J := fun _ hr => hr.2
    have hc := hm.countable_of_injOn ((strict_ratio ht).injOn.mono (fun _ hr => hr.1)) h
    rw [ae_iff]
    refine (hc.mono ?_).measure_zero _
    intro r hr
    by_contra hd
    exact hr (fun hz hj => hd ⟨hz.2,hj⟩)
  exact .of_forall fun _ hz => (ht hz.1).elim

variable [TopologicalSpace.SeparableSpace H]

theorem almost_caps (q : Lower.Source G τ V) (hm : Dilates G) (θ : ℝ) :
    ∀ᵐ r : ℝ, (θ,r) ∈ Loop.patch →
      Caps (Table.net G (θ,r)) (Loop.Ratio.radius (θ,r)) := by
  filter_upwards [avoid (countable_caps q hm) θ] with r h hr
  by_contra hn
  exact h hr ⟨ratio_mem hr,fun he => hn (he _ (orbit_pos hr))⟩

theorem almost_family {D : ℝ → Set ℂ} (d : Family D)
    (q : Lower.Source G τ V) (hm : Dilates G) (θ : ℝ) :
    ∀ᵐ r : ℝ, (θ,r) ∈ Loop.patch →
      InteriorExact (Table.net G (θ,r)) (envelope (Loop.Ratio.radius (θ,r)))
        (D (Loop.Ratio.radius (θ,r))) := by
  filter_upwards [avoid (d.exception q hm) θ] with r h hr
  by_contra hn
  exact h hr ⟨ratio_mem hr,fun he => hn (he _ (orbit_pos hr))⟩

theorem almost_list [Countable ι] {D : ι → ℝ → Set ℂ} (d : ∀ i, Family (D i))
    (q : Lower.Source G τ V) (hm : Dilates G) (θ : ℝ) :
    ∀ᵐ r : ℝ, (θ,r) ∈ Loop.patch →
      Caps (Table.net G (θ,r)) (Loop.Ratio.radius (θ,r)) ∧
      ∀ i, InteriorExact (Table.net G (θ,r)) (envelope (Loop.Ratio.radius (θ,r)))
        (D i (Loop.Ratio.radius (θ,r))) := by
  have he := ae_all_iff.mpr fun i => almost_family (d i) q hm θ
  filter_upwards [almost_caps q hm θ,he] with _ h hh hr
  exact ⟨h hr,fun i => hh i hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

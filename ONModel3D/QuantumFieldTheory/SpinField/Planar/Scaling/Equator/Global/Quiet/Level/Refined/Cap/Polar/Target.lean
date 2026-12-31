module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Polar.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Inside
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! A fixed signed offset excludes at most countably many widths
in the relative commutant test. The radius need not be generic
in the absolute plane. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar

open Real Set Metric MeasureTheory Filter
open Refined.Latitude (belt widths)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Loop.Time
open Cell (chartRadius envelope InteriorExact Dilates)
open Loop.Ratio (radius)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index} {θ r d : ℝ}

theorem fits (ht : θ ∈ belt) (hr : r ∈ widths) (hd : d ∈ offsets) :
    size (θ,r) (r+d) < 1 - Physical.thickness (radius (θ,r)) := by
  have hz : (θ,r) ∈ Loop.patch := ⟨ht,hr⟩
  have h₀ : r+d < θ-r := by linarith only [hr.2,hd.2,ht.1,pi_gt_three]
  have he := Corner.Shape.radius_strict (interior hr hd) (Location.north.interior hz) h₀
  unfold size
  rw [div_lt_iff₀' (orbit_pos hz),(Table.scales hz).1]
  exact he

theorem room (ht : θ ∈ belt) (hr : r ∈ widths) (hd : d ∈ offsets) :
    size (θ,r) (r+d) + dist (0:ℂ) 0 < 2 := by
  have hz := ratio_mem (z := (θ,r)) ⟨ht,hr⟩
  rw [dist_self,add_zero]
  exact (fits ht hr hd).trans (by linarith only [(Physical.gap_one hz).pos])

theorem inside (ht : θ ∈ belt) (hr : r ∈ widths) (hd : d ∈ offsets) :
    ball (0:ℂ) (size (θ,r) (r+d)) ⊆ Physical.hull (radius (θ,r)) :=
  (ball_subset_ball (fits ht hr hd).le).trans
    (Location.north.inside (ratio_mem (z := (θ,r)) ⟨ht,hr⟩))

variable [TopologicalSpace.SeparableSpace H]

theorem targets (q : Lower.Source G τ V) (hm : Dilates G)
    (ht : θ ∈ belt) (hd : d ∈ offsets) :
    ∀ᵐ r : ℝ, r ∈ widths →
      Target (Table.net G (θ,r)) (radius (θ,r)) 0 (size (θ,r) (r+d)) := by
  let A := {t ∈ Ioo (0:ℝ) (1-dist (0:ℂ) 0) |
    ¬ InteriorExact (planeNet G.net) (ball 0 1) (ball 0 t)}
  have hc : A.Countable := Radius.inside q hm 0 0 1
  let B := {r ∈ widths | ratio θ d r ∈ A}
  have hf : MapsTo (ratio θ d) B A := fun _ h => h.2
  have hx := hf.countable_of_injOn ((strict ht hd).injOn.mono fun _ h => h.1) hc
  have havoid : ∀ᵐ r : ℝ, r ∉ B := by simpa [ae_iff] using hx.measure_zero volume
  filter_upwards [havoid] with r hn hr
  have hz : (θ,r) ∈ Loop.patch := ⟨ht,hr⟩
  have hp := orbit_pos hz
  have hk := ratio_mem hz
  have hr' := Cell.chart_pos hk
  have hb : 0 < size (θ,r) (r+d) := div_pos (Corner.Shape.radius_pos (interior hr hd)) hp
  have he := inside ht hr hd
  refine ⟨hk,hb,room ht hr hd,he,?_,?_⟩
  · apply (Cell.interior_scaled hp (hm _ hp) isOpen_ball isBounded_ball
      isOpen_ball isBounded_ball).mpr
    apply (Radius.inner (Radius.zoom_acts q hm 0 hr') isOpen_ball isBounded_ball
      isOpen_ball isBounded_ball).mp
    rw [Radius.zoom_ball,Radius.zoom_ball,div_self hr'.ne']
    refine by_contra fun h => hn ⟨hr,⟨⟨div_pos hb hr',?_⟩,h⟩⟩
    rw [ratio,dist_self,sub_zero,div_lt_one hr']
    linarith only [room ht hr hd,dist_self (0:ℂ),Cell.chart_large hk]
  apply (Cell.exterior_scaled hp (hm _ hp) isOpen_ball isBounded_ball
    isOpen_ball isBounded_ball).mpr
  exact Radius.disk q hm hr' hb (he.trans (Window.hull hk).inside)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Panel

/-! # Selecting the nearest complete-grid sensor at each spin

The half-open cell convention assigns boundary points to one sensor.
This assignment depends only on the positions in the public plan and
is independent of the heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal

variable {I : Type} {N : Nets} {ω : Nets.Sample} {b : Bool} {r L : ℕ}
    {c v x : Site} {j : I → Nets.Label} {A : Finset I}

def nearestSite (N : Nets) (ω : Nets.Sample) (b : Bool) (x : Site) : Site :=
  nearest ((N.frame ω.1 b).symm (Grid.embed x) - (Nets.side ω b).1.1)

theorem nearestSite_error (N : Nets) (ω : Nets.Sample) (b : Bool) (x : Site) :
    Grid.embed x - N.point ω (b,nearestSite N ω b x) =
      N.frame ω.1 b (phase ((N.frame ω.1 b).symm (Grid.embed x) - (Nets.side ω b).1.1)) := by
  let H := N.frame ω.1 b
  let z := (Nets.side ω b).1.1
  change Grid.embed x - H (z + embed (nearest (H.symm (Grid.embed x) - z))) =
    H (phase (H.symm (Grid.embed x) - z))
  rw [phase,sub_sub, map_sub, H.apply_symm_apply]

theorem nearestSite_bound (N : Nets) (ω : Nets.Sample) (b : Bool) (x : Site) :
    ‖Grid.embed x - N.point ω (b,nearestSite N ω b x)‖ ≤ N.length b / N.k := by
  rw [nearestSite_error]
  let z := (N.frame ω.1 b).symm (Grid.embed x) - (Nets.side ω b).1.1
  have hp : 0 ≤ N.length b / N.k := div_nonneg (N.length_pos _).le (Nat.cast_nonneg _)
  change ‖(N.length b / N.k) • Grid.turn ω.1 (phase z)‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg hp]
  exact mul_le_of_le_one_right hp ((Grid.turn_le _ _).trans (by linarith [Height.phase_bound z]))

theorem nearestSite_mem (N : Nets) (ω : Nets.Sample) (b : Bool) (hx : x ∈ box r) :
    x ∈ N.footprint r ω (b,nearestSite N ω b x) := by
  refine N.mem_footprint.mpr ⟨hx,(nearestSite_bound N ω b x).trans ?_⟩
  exact div_le_div_of_nonneg_left (N.length_pos _).le (by norm_num)
    (by linarith [N.hk])

theorem Panel.in_box (p : Panel N r ω b j A c L v) (hx : x ∈ ball c L v 3) : x ∈ box r := by
  apply p.inside
  rw [ball,mem_move_box] at hx ⊢
  exact hx.trans (Nat.cast_le.mpr (by omega))

theorem Panel.covers (p : Panel N r ω b j A c L v) (hx : x ∈ ball c L v 3) :
    ∃ i ∈ A, j i = (b,nearestSite N ω b x) :=
  p.full _ rfl ⟨x,nearestSite_mem N ω b (p.in_box hx),hx⟩

theorem Panel.inner_cover (p : Panel N r ω b j A c L v) (hx : x ∈ ball c L v 3)
    (hs : ‖x - center c L v‖ ≤ N.length b / 3) :
    ∃ i ∈ innerRows N ω c L v j A, j i = (b,nearestSite N ω b x) := by
  obtain ⟨i,hi,he⟩ := p.covers hx
  refine ⟨i,mem_innerRows.mpr ⟨hi,?_⟩,he⟩
  rw [he,inner]
  have hn := norm_sub_le_norm_sub_add_norm_sub (Grid.embed (center c L v))
    (Grid.embed x) (N.point ω (b,nearestSite N ω b x))
  rw [norm_sub_rev (Grid.embed (center c L v)) (Grid.embed x),← Grid.embed_sub,
    Grid.norm_embed] at hn
  have hu := (nearestSite_bound N ω b x).trans
    (div_le_self (N.length_pos _).le (show 1 ≤ (N.k : ℝ) by linarith [N.hk]))
  linarith only [p.fits b,N.length_pos b,hs,hn,hu]

theorem Panel.interior_cover (p : Panel N r ω b j A c L v) (hx : x ∈ ball c L v 3)
    (h : ∀ d, N.length d ≤ (3 : ℝ) / 10 * width L)
    (hs : ‖x - center c L v‖ < (33 : ℝ) / 20 * width L) :
    ∃ i ∈ innerRows N ω c L v j A, j i = (b,nearestSite N ω b x) := by
  obtain ⟨i,hi,he⟩ := p.covers hx
  refine ⟨i,mem_innerRows.mpr ⟨hi,?_⟩,he⟩
  by_contra hn
  have hu : x ∈ N.footprint r ω (j i) := by
    rw [he]
    exact nearestSite_mem N ω b (p.in_box hx)
  exact hs.not_ge (outer_rows_support h (mem_outerRows.mpr ⟨hi,hn⟩) hu)

theorem Panel.exterior_cover (p : Panel N r ω b j A c L v) (hx : x ∈ ball c L v 3)
    (h : ∀ d, N.length d ≤ (3 : ℝ) / 10 * width L)
    (hs : 2 * (width L : ℝ) ≤ ‖x - center c L v‖) :
    ∃ i ∈ outerRows N ω c L v j A, j i = (b,nearestSite N ω b x) := by
  obtain ⟨i,hi,he⟩ := p.covers hx
  refine ⟨i,mem_outerRows.mpr ⟨hi,?_⟩,he⟩
  intro hn
  have hu : x ∈ N.footprint r ω (j i) := by
    rw [he]
    exact nearestSite_mem N ω b (p.in_box hx)
  exact hs.not_gt (inner_rows_support h (mem_innerRows.mpr ⟨hi,hn⟩) hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end

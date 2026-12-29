module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Terminal.Signal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! The last noisy separator simultaneously reproduces both exterior pairings. Its precision is measured in the original susceptibility units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology
open Finset LayerBridge.Surface
open scoped Classical
open LayerBridge.Exterior (read continuous_read)
local notation "Ω" => SpinConfiguration 2
variable {β : ℝ} {ν : ProbabilityMeasure Ω} {W A B V : Finset Site}
    {F G : Ω → ℝ}

open StatisticalMechanics.PhaseDiagram Stress.Fixed.Construction

theorem terminal (hb : β ∈ Set.Icc (betaChi / 2) betaChi)
    (hν : IsFreeBoundaryState β ν) {r : ℕ} (g : Ramp.Gap 0 r ∅) {d : Ramp.Rate} {N : ℝ}
    (h : Ramp.Ready d r g.width N) (hc : 1000 * (1 + |betaChi|) ≤ d.C)
    (hl : (r:ℝ) ≤ N ^ (4*d.p)) :
    let Y := g.screen (N ^ (16*d.p))
    Panel.Reads ν (boxSum ν r) Y g.P g.Q (d.limit N) ∧
    Panel.Reads ν (boxSum ν r) Y g.Q g.P (d.limit N) := by
  let s := N ^ (16*d.p)
  let X := boxSum ν r
  have hn : 1 ≤ N := by linarith [h.two]
  have hr := (one_le_pow₀ hn).trans h.radius
  have hs : 1 ≤ s := one_le_pow₀ hn
  have hb' := Length.in_band hb
  have hx : 0 < X := by
    have ha : Length.Return.Active ν := ⟨β,hb',StatisticalMechanics.free_unique hν
      (XY.freeState_free hb'.1.le)⟩
    exact Critical.susceptibility_pos ha.regular.nonneg _
  have he : 24 * |β| * (g.face.card * (8 * Real.sqrt X / s)) ≤ d.limit N := by
    have hface := (g.face_count hr).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2) (by norm_num))
    have hm : Real.sqrt X ≤ 6 * N ^ (6*d.p) := Ramp.mass ν hr hn hl
    have hβ : 24 * |β| * 8 ≤ d.C := by
      rw [abs_of_pos hb'.1]
      linarith only [hc,hb.2,le_abs_self betaChi,abs_nonneg betaChi]
    have hsp : 0 < s := by linarith only [hs]
    refine le_trans ?_ h.last
    rw [show 24 * |β| * ((g.face.card:ℝ) * (8 * Real.sqrt X / s)) =
      g.face.card * ((24 * |β| * 8) * Real.sqrt X / s) by ring]
    exact mul_le_mul hface (div_le_div_of_nonneg_right
      (mul_le_mul hβ hm (Real.sqrt_nonneg _) (by linarith only [d.constant])) hsp.le)
      (by positivity) (by positivity)
  let n := ⌊g.b * r⌋₊ - 1
  let V := move (0 : Site) (box n)
  have hr' := g.radii (h.thick g.width_pos)
  have hn' : n + 1 = ⌊g.b * r⌋₊ := by unfold n; omega
  have hv : V ⊆ Ramp.ball 0 r g.b :=
    map_subset_map.mpr ((monotone_nat_of_le_succ Pressure.box_succ) (by omega))
  have hp : g.P ⊆ V := g.inside.trans <|
    map_subset_map.mpr ((monotone_nat_of_le_succ Pressure.box_succ) (by unfold n; omega))
  have hw : g.face = Ramp.ball 0 r g.b \ V := by
    unfold V Ramp.Gap.face Ramp.ball cubeWall move
    rw [Finset.map_sdiff]
  have hd : Disjoint V g.face := by rw [hw]; exact disjoint_sdiff
  have hq : Disjoint V g.Q := (g.outside.mono_right hv).symm
  have hw' : neighborhood V ⊆ V ∪ g.face := by
    rw [hw,union_sdiff_of_subset hv]
    have hv' := Ramp.neighbor_ball 0 n
    rw [hn'] at hv'
    exact hv'
  have hqw : Disjoint g.Q g.face := g.outside.mono_right
    ((g.face_subset (h.thick g.width_pos)).trans sdiff_subset)
  constructor
  · intro F hf hb
    obtain ⟨q,hq',hu⟩ := signal β ν hf hx hs g.face
    refine ⟨q,hq',fun G hg ha => ?_⟩
    have hr := (split hν hp hw' (disjoint_union_right.mpr ⟨hq,hd⟩)
      hg ha hf hb (read_test (test_answer β ν g.face hf)) read_depends).1 (projects hν hf hqw hb)
    exact (congrArg (fun a => |a - (∫ σ, G σ * Gaussian.smooth q
      (vector X (Ramp.flat g.face s) σ) ∂ν.toMeasure)|) hr).trans_le ((hu G hg).trans he)
  · intro F hf ha
    obtain ⟨q,hq',hu⟩ := signal β ν hf hx hs g.face
    refine ⟨q,hq',fun G hg hb => ?_⟩
    have hr := (split hν hp hw' (disjoint_union_right.mpr ⟨hq,hd⟩)
      hf ha hg hb (read_test (test_answer β ν g.face hf)) read_depends).2
      (projects hν hf (hd.mono_left hp) ha)
    exact (congrArg (fun a => |a - (∫ σ, G σ * Gaussian.smooth q
      (vector X (Ramp.flat g.face s) σ) ∂ν.toMeasure)|) hr).trans_le ((hu G hg).trans he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen
end

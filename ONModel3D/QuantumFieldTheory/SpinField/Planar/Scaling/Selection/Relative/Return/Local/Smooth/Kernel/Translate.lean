module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Kernel.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid.Continuous

/-! Grid translations approximate any common real displacement.
The grid error and continuity preserve the exact invariant reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Reference
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module Filter Metric
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "B" => QuotientRing (Fin r) a.drift M

def translateReal (c : Fin 3 → ℝ) (x : Region q) : Region q := fun i => c i.2 + x i

theorem separated_translateReal (c : Fin 3 → ℝ) {x : Region q} (hx : x ∈ separated q) :
    translateReal c x ∈ separated q := by
  intro i j h
  apply hx
  funext k
  exact add_left_cancel (congrFun h k)

theorem kernel_translateReal (h : Available s) (P : Fin q → Label s) (c : Fin 3 → ℝ)
    {x : Region q} (hx : x ∈ separated q) :
    kernel a M P (translateReal c x) = kernel a M P x := by
  let y := translateReal c x
  have hy : y ∈ separated q := separated_translateReal c hx
  let b := width m
  have hb : 1 < b := by exact_mod_cast ((by norm_num : (1:ℝ) < 2).trans v.wide)
  let w (n : ℕ) : Mesh q := fun i => Grid.snap b n c i.2 + Grid.snap b n x i
  let yn (n : ℕ) := Grid.point b n (w n)
  have ht : Tendsto yn atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have h₁ := tendsto_pi_nhds.mp (Grid.point_snap_tendsto hb c) i.2
    have h₂ := tendsto_pi_nhds.mp (Grid.point_snap_tendsto hb x) i
    simpa only [yn, Grid.point, w, Int.cast_add, add_div, y, translateReal] using h₁.add h₂
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp open_separated y hy
  let K := closedBall y (ε/2)
  have hK : K ⊆ separated q := fun _ hz =>
    hball (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith)))
  have hKn : ∀ᶠ n in atTop, yn n ∈ K :=
    ht.eventually (closedBall_mem_nhds _ (by positivity))
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub, sub_eq_zero, kernel_read a M h P L hy]
  let F := gridRead a M L P
  let G := Grid.limit b F []
  have hF := h.estimates a M P L
  have hc : ContinuousAt G y :=
    (Grid.limit_continuousOn hb open_separated hF []).continuousAt (open_separated.mem_nhds hy)
  obtain ⟨C,_,hC⟩ := Grid.limit_grid_error hb open_separated hF
    (isCompact_closedBall y (ε/2)) hK (show 0 < (1:ℕ) by decide)
  have hd : Tendsto (fun n => dist (G (yn n)) (F n (w n))) atTop (𝓝 0) := by
    have hm : Tendsto (fun n => C * Grid.mesh b n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (Grid.tendsto_mesh hb).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hm
    filter_upwards [hC,hKn] with n hn hk
    rw [dist_eq_norm]
    simpa only [G, F, yn, pow_one] using hn (w n) hk
  have hleft : Tendsto (fun n => F n (w n)) atTop (𝓝 (G y)) := (hc.tendsto.comp ht).congr_dist hd
  have hright := kernel_tendsto a M h P L hx
  apply tendsto_nhds_unique hleft
  exact hright.congr fun n => (gridRead_translate a M L P n (Grid.snap b n c) _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end

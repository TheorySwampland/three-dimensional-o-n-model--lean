module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Riemann

/-! Lattice sums over a compact shell with a uniformly convergent summand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open UniqueCFT.Rigidity.Profile (Vector)
open Smooth (Grid.point Grid.snap)

section Grid

variable {c : ℕ} {W F : Vector → ℝ} {η Λ : ℝ} {ε : ℕ → ℝ} {g : ℕ → (Fin 3 → ℤ) → ℝ}

theorem shell_grid (hc : 1 < c) (hW : Continuous W) (hη : 0 < η) (h₀ : ∀ x, ‖x‖ < η → W x = 0)
    (h₁ : ∀ x, Λ < ‖x‖ → W x = 0) (hF : ContinuousOn F {x | x ≠ 0}) (hε : Tendsto ε atTop (𝓝 0))
    (hg : ∀ᶠ n in atTop, ∀ u, η ≤ ‖Grid.point c n u‖ → ‖Grid.point c n u‖ ≤ Λ →
      |g n u-F (Grid.point c n u)| ≤ ε n) :
    Tendsto (fun n => ((c:ℝ)^(3*n))⁻¹ * ∑' u, W (Grid.point c n u)*g n u) atTop (𝓝 (∫ x, W x*F x)) := by
  have hw : 0 < c := zero_lt_one.trans hc
  have hball : IsCompact {x : Vector | ‖x‖ ≤ Λ} := by
    simpa only [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0:Vector) Λ
  obtain ⟨C₀,hC₀⟩ := hball.exists_bound_of_continuousOn hW.continuousOn
  obtain ⟨C₁,hC₁⟩ := (hball.inter_left (isClosed_le continuous_const continuous_norm :
    IsClosed {x : Vector | η ≤ ‖x‖})).exists_bound_of_continuousOn
      (hF.mono fun x hx => norm_pos_iff.mp (hη.trans_le hx.1))
  have hcont : Continuous fun x => W x*F x := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x = 0
    · subst x
      have hz : (fun x => W x*F x) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds (0:Vector) hη] with x hx
        rw [h₀ x (by rwa [Metric.mem_ball,dist_zero_right] at hx),zero_mul]
      exact continuousAt_const.congr hz.symm
    · exact hW.continuousAt.mul (hF.continuousAt (isOpen_ne.mem_nhds hx))
  have hmesh := Smooth.Grid.tendsto_mesh hc
  refine grid_dominated hw (g := fun n u => W (Grid.point c n u)*g n u)
    (G := (Metric.closedBall (0:Vector) (Λ+1)).indicator fun _ => |C₀| * (|C₁|+1)) ?_ ?_
      (.of_forall fun x => ?_)
  · exact (MeasureTheory.integrableOn_const (MeasureTheory.measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  · filter_upwards [hg,hε.eventually_le_const zero_lt_one,hmesh.eventually_le_const zero_lt_one]
      with n hn hε₁ hm x
    let y := Grid.point c n (Grid.snap c n x)
    have hy : dist y x ≤ 1 := (Smooth.Grid.point_snap_dist hw n x).trans hm
    have hpos : 0 ≤ (Metric.closedBall (0:Vector) (Λ+1)).indicator (fun _ => |C₀| * (|C₁|+1)) x :=
      Set.indicator_nonneg (fun _ _ => by positivity) x
    change |W y*g n (Grid.snap c n x)| ≤ _
    by_cases hz : W y = 0
    · rw [hz,zero_mul,abs_zero]
      exact hpos
    have hy₀ : η ≤ ‖y‖ := le_of_not_gt fun h => hz (h₀ y h)
    have hy₁ : ‖y‖ ≤ Λ := le_of_not_gt fun h => hz (h₁ y h)
    have hx : x ∈ Metric.closedBall (0:Vector) (Λ+1) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      have h₂ := norm_le_norm_add_norm_sub y x
      rw [← dist_eq_norm] at h₂
      linarith
    rw [Set.indicator_of_mem hx,abs_mul]
    refine mul_le_mul ((hC₀ y hy₁).trans (le_abs_self _)) ?_ (abs_nonneg _) (abs_nonneg _)
    have h₃ := hn _ hy₀ hy₁
    have h₄ := hC₁ y ⟨hy₀,hy₁⟩
    rw [Real.norm_eq_abs] at h₄
    have h₅ := abs_sub_abs_le_abs_sub (g n (Grid.snap c n x)) (F y)
    linarith [le_abs_self C₁]
  · have hs := (hcont.tendsto x).comp (Smooth.Grid.point_snap_tendsto hc x)
    have he : Tendsto (fun n => |C₀| * |ε n|) atTop (𝓝 0) := by
      simpa only [abs_zero,mul_zero] using hε.abs.const_mul |C₀|
    refine hs.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ he)
    filter_upwards [hg] with n hn
    let y := Grid.point c n (Grid.snap c n x)
    change dist (W y*F y) (W y*g n (Grid.snap c n x)) ≤ _
    rw [Real.dist_eq,← mul_sub,abs_mul,abs_sub_comm]
    by_cases hz : W y = 0
    · rw [hz,abs_zero,zero_mul]
      positivity
    have hy₀ : η ≤ ‖y‖ := le_of_not_gt fun h => hz (h₀ y h)
    have hy₁ : ‖y‖ ≤ Λ := le_of_not_gt fun h => hz (h₁ y h)
    exact mul_le_mul ((hC₀ y hy₁).trans (le_abs_self _)) ((hn _ hy₀ hy₁).trans (le_abs_self _))
      (abs_nonneg _) (abs_nonneg _)

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end

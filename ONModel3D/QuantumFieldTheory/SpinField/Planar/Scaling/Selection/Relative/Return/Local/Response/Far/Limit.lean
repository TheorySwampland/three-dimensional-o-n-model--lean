module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Riemann
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! The insertion away from the labels: its lattice sum converges to the integral of
the kernel with one more neutral label. -/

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

open Smooth (Available Label Region separated positions neutral insertionInput kernel Grid.point Grid.snap)
open UniqueCFT.Rigidity.Profile (Vector)
open Letter.Packet.Field.Low (Outer Inner)
open Product (joint)
open MeasureTheory (Integrable volume)

variable {q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s)

private theorem depth_bound {x y : Vector} (h : dist y x ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (1+‖y‖)^(-t) ≤ 2^t*(1+‖x‖)^(-t) := by
  have hx : 0 < 1+‖x‖ := by positivity
  have hy : 0 < 1+‖y‖ := by positivity
  have h₁ : ‖x‖ ≤ ‖y‖+1 := by
    have h₂ := norm_le_norm_add_norm_sub y x
    rw [← dist_eq_norm] at h₂
    linarith
  rw [Real.rpow_neg hy.le,Real.rpow_neg hx.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity),mul_comm (_^t),← Real.mul_rpow two_pos.le hy.le]
  exact Real.rpow_le_rpow hx.le (by linarith [norm_nonneg y]) ht

include p

private theorem front_control (h : Available s) (P : Fin q → Label s) {y : Fin q → Site}
    (hy : Function.Injective y) (t₀ : ℕ) (j : Fin r) (L : Dual ℝ B) {W : Vector → ℝ}
    (hW : Shielded W (Grid.point (width m) t₀ (meshOf y))) :
    ∃ G : Vector → ℝ, Integrable G ∧ ∀ᶠ n in atTop, ∀ x : Vector,
      |W (Grid.point (width m) n (Grid.snap (width m) n x))*
        L (frontReading a M w P t₀ y n j (Grid.snap (width m) n x))| ≤ G x := by
  let c := Grid.point (width m) t₀ (meshOf y)
  obtain ⟨V⟩ := h.2 3 le_rfl
  have hw : 0 < width m := Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
  have hw₁ : 1 < width m := by exact_mod_cast Smooth.base_one v
  obtain ⟨η,hη,hz⟩ := hW.zero
  obtain ⟨C₀,hC₀⟩ := hW.bounded
  have hC₀' : 0 ≤ C₀ := (abs_nonneg _).trans (hC₀ 0)
  obtain ⟨δ,hδ,C₁,hC₁,Λ,h₁⟩ := front_far a M w p h P hy t₀ j L
  obtain ⟨ε,hε,h₂⟩ := front_near a M p w h P hy t₀ j L Λ hη
  have hk : ContinuousOn (fun x => L (kernel a M (Fin.cons (neutral p w j) P) x)) (shell Λ η c) :=
    (Smooth.kernel_smooth a M h _ L).continuousOn.mono (shell_separated hη (meshOf_separated hy t₀))
  obtain ⟨C₂,hC₂⟩ := (shell_compact Λ η c).exists_bound_of_continuousOn hk
  let t := 3+δ
  have ht : 0 ≤ t := by positivity
  let D := max C₁ ((|C₂|+1)*(1+|Λ|)^t)
  have hD : 0 ≤ D := hC₁.trans (le_max_left _ _)
  refine ⟨fun x => C₀*(D*(2^t*(1+‖x‖)^(-t))),?_,?_⟩
  · refine (((integrable_one_add_norm (μ := MeasureTheory.volume) (r := t) ?_).const_mul _).const_mul _).const_mul _
    rw [Module.finrank_fin_fun]
    dsimp only [t]
    push_cast
    linarith
  filter_upwards [h₂,eventually_ge_atTop t₀,hε.eventually_le_const zero_lt_one,
    (Smooth.Grid.tendsto_mesh hw₁).eventually_le_const zero_lt_one] with n h₂ hn hε₁ hm x
  let u := Grid.snap (width m) n x
  let x' := Grid.point (width m) n u
  have hx : dist x' x ≤ 1 := (Smooth.Grid.point_snap_dist hw n x).trans hm
  have hpos : 0 ≤ C₀*(D*(2^t*(1+‖x‖)^(-t))) := by positivity
  change |W x'*L (frontReading a M w P t₀ y n j u)| ≤ _
  by_cases hW₀ : W x' = 0
  · rw [hW₀,zero_mul,abs_zero]
    exact hpos
  have hη' (i) : η ≤ ‖x'-positions c i‖ := le_of_not_gt fun hi => hW₀ (hz x' i hi)
  rw [abs_mul]
  refine mul_le_mul (hC₀ x') ?_ (abs_nonneg _) hC₀'
  refine (show _ ≤ D*(1+‖x'‖)^(-t) from ?_).trans (mul_le_mul_of_nonneg_left (depth_bound hx ht) hD)
  have hp : 0 < 1+‖x'‖ := by positivity
  by_cases hΛ : Λ ≤ ‖x'‖
  · exact (h₁ n hn u hΛ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hΛ' := (not_le.mp hΛ).le
    have h₃ := h₂ u hΛ' hη'
    have h₄ := hC₂ (front x' c) ⟨x',⟨hΛ',hη'⟩,rfl⟩
    rw [Real.norm_eq_abs] at h₄
    have h₅ : |L (frontReading a M w P t₀ y n j u)| ≤ |C₂|+1 := by
      have h₆ := abs_sub_abs_le_abs_sub (L (frontReading a M w P t₀ y n j u))
        (L (kernel a M (Fin.cons (neutral p w j) P) (front x' c)))
      linarith [le_abs_self C₂]
    refine h₅.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right C₁ _) (by positivity)))
    rw [Real.rpow_neg hp.le,mul_assoc]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [← div_eq_mul_inv,one_le_div (by positivity)]
    exact Real.rpow_le_rpow hp.le (by linarith [le_abs_self Λ]) ht

private theorem front_pointwise (h : Available s) (P : Fin q → Label s) {y : Fin q → Site}
    (hy : Function.Injective y) (t₀ : ℕ) (j : Fin r) (L : Dual ℝ B) {W : Vector → ℝ}
    (hW : Shielded W (Grid.point (width m) t₀ (meshOf y))) (x : Vector) :
    Tendsto (fun n => W (Grid.point (width m) n (Grid.snap (width m) n x))*
        L (frontReading a M w P t₀ y n j (Grid.snap (width m) n x))) atTop
      (𝓝 (W x*L (kernel a M (Fin.cons (neutral p w j) P)
        (front x (Grid.point (width m) t₀ (meshOf y)))))) := by
  let c := Grid.point (width m) t₀ (meshOf y)
  have hw : 0 < width m := Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
  have hw₁ : 1 < width m := by exact_mod_cast Smooth.base_one v
  obtain ⟨η,hη,hz⟩ := hW.zero
  obtain ⟨C₀,hC₀⟩ := hW.bounded
  obtain ⟨ε,hε,h₂⟩ := front_near a M p w h P hy t₀ j L (‖x‖+1) hη
  let g (x : Vector) := W x*L (kernel a M (Fin.cons (neutral p w j) P) (front x c))
  have hg : Continuous g := hW.product (meshOf_separated hy t₀)
    (Smooth.kernel_smooth a M h (Fin.cons (neutral p w j) P) L).continuousOn
  have hs := (hg.tendsto x).comp (Smooth.Grid.point_snap_tendsto hw₁ x)
  have he : Tendsto (fun n => C₀*|ε n|) atTop (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using hε.abs.const_mul C₀
  refine hs.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ he)
  filter_upwards [h₂,(Smooth.Grid.tendsto_mesh hw₁).eventually_le_const zero_lt_one] with n h₂ hm
  let u := Grid.snap (width m) n x
  let x' := Grid.point (width m) n u
  have hC : 0 ≤ C₀ := (abs_nonneg _).trans (hC₀ 0)
  change dist (W x'*L (kernel a M (Fin.cons (neutral p w j) P) (front x' c)))
    (W x'*L (frontReading a M w P t₀ y n j u)) ≤ _
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_sub_comm]
  have hx : ‖x'‖ ≤ ‖x‖+1 := by
    have h₃ := (Smooth.Grid.point_snap_dist hw n x).trans hm
    rw [dist_eq_norm] at h₃
    exact (norm_le_norm_add_norm_sub' x' x).trans (add_le_add le_rfl h₃)
  by_cases hW₀ : W x' = 0
  · rw [hW₀,abs_zero,zero_mul]
    positivity
  · exact mul_le_mul (hC₀ x') ((h₂ u hx fun i => le_of_not_gt fun hi => hW₀ (hz x' i hi)).trans
      (le_abs_self _)) (abs_nonneg _) hC

theorem far_limit (h : Available s) (P : Fin q → Label s) {y : Fin q → Site}
    (hy : Function.Injective y) (t₀ : ℕ) (j : Fin r) (L : Dual ℝ B) {W : Vector → ℝ}
    (hW : Shielded W (Grid.point (width m) t₀ (meshOf y))) :
    let f := fun x => W x*L (kernel a M (Fin.cons (neutral p w j) P)
      (front x (Grid.point (width m) t₀ (meshOf y))))
    Integrable f ∧ Tendsto (fun n => (b^(3*n))⁻¹ * ∑' u : Site, W (Grid.point (width m) n u)*
      L (frontReading a M w P t₀ y n j u)) atTop (𝓝 (∫ x, f x)) := by
  intro f
  have hw : 0 < width m := Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
  obtain ⟨G,hG,hb⟩ := front_control a M p w h P hy t₀ j L hW
  have hl := front_pointwise a M p w h P hy t₀ j L hW
  let g (n : ℕ) (u : Fin 3 → ℤ) := W (Grid.point (width m) n u)*L (frontReading a M w P t₀ y n j u)
  exact ⟨grid_integrable (g := g) hG hb (.of_forall hl),
    grid_dominated hw (g := g) hG hb (.of_forall hl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Law
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Error

/-! One integrable bound for the centered insertion in front of a fixed configuration
at all depths. -/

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

open Smooth (Available Label Region separated positions neutral insertionInput kernel Grid.point)
open UniqueCFT.Rigidity.Profile (Vector)
open Letter.Packet.Field.Low (Outer Inner)
open Product (joint)

variable {q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s)

/-- The centered insertion at one site in front of the labels at the same depth. -/
def frontReading (P : Fin q → Label s) (t₀ : ℕ) (y : Fin q → Site) (n : ℕ) (j : Fin r) (u : Site) : B :=
  joint a M (Fin.cons (insertionInput w n j) (Smooth.batch P n) : Fin (q+1) → Test)
    (Fin.cons u (behind m t₀ y n))

theorem insertion_reading (n : ℕ) (j : Fin r) :
    a.eval M (reading s.dynamics.Q (insertionInput w n j)) = 0 := by
  refine (Smooth.insertion_apply a M w w.centered n j (reading s.dynamics.Q)).trans ?_
  exact sum_eq_zero fun l _ => by rw [centered_reading,mul_zero]

include p

theorem front_near (h : Available s) (P : Fin q → Label s) {y : Fin q → Site}
    (hy : Function.Injective y) (t₀ : ℕ) (j : Fin r) (L : Dual ℝ B) (Λ : ℝ) {η : ℝ} (hη : 0 < η) :
    let c := Grid.point (width m) t₀ (meshOf y)
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ u : Site,
      let x := Grid.point (width m) n u
      ‖x‖ ≤ Λ → (∀ i, η ≤ ‖x-positions c i‖) → |L (frontReading a M w P t₀ y n j u) -
        L (kernel a M (Fin.cons (neutral p w j) P) (front x c))| ≤ ε n := by
  intro c
  obtain ⟨ε,hε,h₁⟩ := insertion_compact a M p w h P j L (shell_compact Λ η c)
    (shell_separated hη (meshOf_separated hy t₀))
  refine ⟨ε,hε,?_⟩
  filter_upwards [h₁,eventually_ge_atTop t₀] with n h₁ hn u x hx hx'
  have h₂ := h₁ (meshOf (Fin.cons u (behind m t₀ y n)))
  rw [front_point hn,sites_meshOf] at h₂
  exact h₂ ⟨x,⟨hx,hx'⟩,rfl⟩

omit p

private theorem norm_point (n : ℕ) (u : Site) : ‖Grid.point (width m) n u‖ = ‖u‖/b^n := by
  have hw : 0 < width m := Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
  have h := Smooth.Grid.point_dist hw n u 0
  have h₀ : Grid.point (width m) n (0:Site) = 0 := by
    funext i
    simp only [Grid.point,Pi.zero_apply,Int.cast_zero,zero_div]
  rw [h₀,dist_zero_right,sub_zero] at h
  rw [h,Smooth.Grid.mesh]
  field_simp

theorem front_far (p : Projection z) (h : Available s) (P : Fin q → Label s) {y : Fin q → Site}
    (hy : Function.Injective y) (t₀ : ℕ) (j : Fin r) (L : Dual ℝ B) :
    ∃ δ > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ Λ : ℝ, ∀ n ≥ t₀, ∀ u : Site,
      let x := Grid.point (width m) n u
      Λ ≤ ‖x‖ → |L (frontReading a M w P t₀ y n j u)| ≤ C*(1+‖x‖)^(-(3+δ)) := by
  have hb := Smooth.base_one v
  have hb₀ := zero_lt_one.trans hb
  let K := b+∑ i, ‖y i‖
  have hs₀ : 0 ≤ ∑ i, ‖y i‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hK : 0 ≤ K := add_nonneg hb₀.le hs₀
  obtain ⟨δ,hδ,C,hC,N,h₁⟩ := far_decay a M h (Smooth.insertion a M p w h j) (insertion_reading a M w · j)
    (fun i => (P i).family a M h) hK t₀ L
  have hs₁ : 0 ≤ 3+δ := by positivity
  refine ⟨δ,hδ,C*(2*b)^(3+δ),by positivity,b^N,fun n hn u => ?_⟩
  intro x hx
  have hx₀ : ‖x‖ = ‖u‖/b^n := norm_point n u
  have hu : b^(n+N) ≤ ‖u‖ := by
    rw [hx₀,le_div_iff₀ (by positivity)] at hx
    rwa [add_comm,pow_add]
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_pow₀ hb.le).trans hu) hb
  have hkn : n+N ≤ k := by
    by_contra hc
    exact absurd (hu.trans_lt hk') (not_lt_of_ge (pow_le_pow_right₀ hb.le (by omega)))
  have hs (u : Site) : ‖(width m)^(n-t₀) • u‖ = b^(n-t₀)*‖u‖ := by
    rw [← natCast_zsmul,norm_smul,Int.norm_natCast]
    push_cast
    rfl
  have hY (i) : ‖behind m t₀ y n i‖ = b^(n-t₀)*‖y i‖ := hs (y i)
  have h₂ := h₁ n (n-t₀) k (by omega) (Nat.sub_le _ _) (by omega) u (behind m t₀ y n)
    (hk'.le.trans (by
      rw [pow_succ,mul_comm]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs₀) (by positivity))) hk
    (fun i => by
      rw [hY,mul_comm]
      exact mul_le_mul_of_nonneg_right ((single_le_sum (f := fun i => ‖y i‖)
        (fun _ _ => norm_nonneg _) (mem_univ i)).trans (le_add_of_nonneg_left hb₀.le)) (by positivity))
    (fun i i' hi => by
      change _ ≤ ‖(width m)^(n-t₀) • y i-(width m)^(n-t₀) • y i'‖
      rw [← smul_sub,hs]
      exact le_mul_of_one_le_right (by positivity)
        (site_one (sub_ne_zero.mpr fun h => hi (hy h))))
  refine h₂.trans ?_
  let t := k-(n-t₀)
  have ht : 1+‖x‖ ≤ 2*b*b^t := by
    have h₃ : ‖x‖ ≤ b*b^t := by
      rw [hx₀,div_le_iff₀ (by positivity),mul_assoc,← pow_add,← pow_succ']
      exact hk'.le.trans (pow_le_pow_right₀ hb.le (by omega))
    have h₄ : 1 ≤ b*b^t := one_le_mul_of_one_le_of_one_le hb.le (one_le_pow₀ hb.le)
    linarith
  have hx₁ : 0 < 1+‖x‖ := by positivity
  have he : (b^(-((3:ℝ)+δ)))^t = (b^t)^(-(3+δ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul hb₀.le,← Real.rpow_mul hb₀.le,mul_comm]
  change C*(b^(-((3:ℝ)+δ)))^t ≤ _
  rw [he,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [Real.rpow_neg (by positivity),Real.rpow_neg hx₁.le,← div_eq_mul_inv,
    inv_le_iff_one_le_mul₀ (by positivity),div_mul_eq_mul_div,one_le_div (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow hx₁.le ht hs₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end

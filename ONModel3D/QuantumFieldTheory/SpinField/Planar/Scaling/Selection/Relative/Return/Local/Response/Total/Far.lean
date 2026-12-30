module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Total.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Limit

/-! The part away from the labels at a fixed cutoff radius, for all insertions at once. -/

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

open UniqueCFT.Rigidity.Profile (Vector Cutoff exterior)
open Smooth (Available Label Region separated positions neutral kernel Grid.point Grid.snap)
open MeasureTheory (Integrable)
open Letter.Packet.Field.Low (Outer Inner)

variable {q : ℕ}

theorem exterior_shielded {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ) {c : Region q}
    (hc : c ∈ separated q) {β : ℝ} (hβ : 1 < β) :
    ∀ᶠ d : ℕ in atTop, Shielded (exterior χ c ((β⁻¹)^d)) c := by
  have hβ₀ := zero_lt_one.trans hβ
  have hr := hχ.radius
  have ht : Tendsto (fun d : ℕ => (ρ+1)*(β⁻¹)^d) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβ₀.le)
      (inv_lt_one_of_one_lt₀ hβ)).const_mul (ρ+1)
  have hg : ∀ᶠ d : ℕ in atTop, ∀ i j : Fin q, i ≠ j →
      (ρ+1)*(β⁻¹)^d < ‖positions c i-positions c j‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ h => (h hij).elim
    · have hp : 0 < ‖positions c i-positions c j‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij (hc h))
      exact (ht.eventually_lt_const hp).mono fun _ h _ => h
  obtain ⟨B₀,hB₀⟩ := hχ.smooth.continuous.bounded_above_of_compact_support hχ.compact
  filter_upwards [hg] with d hd
  let ε := (β⁻¹)^d
  have hε : 0 < ε := by positivity
  refine ⟨?_,⟨1+∑ _ : Fin q, B₀,fun x => ?_⟩,⟨ε,hε,fun x i hi => ?_⟩⟩
  · unfold UniqueCFT.Rigidity.Profile.exterior
    have h := hχ.smooth.continuous
    fun_prop
  · refine (abs_sub _ _).trans (add_le_add abs_one.le ((abs_sum_le_sum_abs ..).trans
      (sum_le_sum fun i _ => hB₀ _)))
  · change 1-∑ j, χ (ε⁻¹ • (x-positions c j)) = 0
    rw [sum_eq_single_of_mem i (mem_univ i) fun j _ hj => ?_,hχ.one _ ?_,sub_self]
    · rw [norm_smul,norm_inv,Real.norm_of_nonneg hε.le]
      exact (inv_mul_le_iff₀ hε).mpr (by rw [mul_one]; exact hi.le)
    · refine hχ.zero _ ?_
      rw [norm_smul,norm_inv,Real.norm_of_nonneg hε.le,← div_eq_inv_mul,lt_div_iff₀ hε]
      have h₁ : ‖positions c i-positions c j‖ ≤ ‖x-positions c i‖+‖x-positions c j‖ := by
        rw [← norm_sub_rev (positions c i) x]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h₂ := hd i j hj.symm
      change (ρ+1)*ε < _ at h₂
      linarith

theorem far_total {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Letter.Period.Neutral s)
    (h : Available s) (P : Fin q → Label s) {y : Fin q → Site} (hy : Function.Injective y) (t₀ : ℕ)
    (L : Fin r → Dual ℝ B) {W : Vector → ℝ} (hW : Shielded W (Grid.point (width m) t₀ (meshOf y))) :
    Tendsto (fun n => (b^(3*n))⁻¹ * ∑' u : Site, W (Grid.point (width m) n u)*
      ∑ j, L j (frontReading a M w P t₀ y n j u)) atTop (𝓝 (∫ x, W x *
        ∑ j, L j (kernel a M (Fin.cons (neutral p w j) P)
          (front x (Grid.point (width m) t₀ (meshOf y)))))) := by
  have hw : 0 < width m := Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
  choose G hG hb using fun j => front_control a M p w h P hy t₀ j (L j) hW
  let g (n : ℕ) (u : Fin 3 → ℤ) := W (Grid.point (width m) n u)*
    ∑ j, L j (frontReading a M w P t₀ y n j u)
  refine grid_dominated hw (g := g) (MeasureTheory.integrable_finsetSum univ fun j _ => hG j) ?_ (.of_forall fun x => ?_)
  · filter_upwards [eventually_all.mpr hb] with n hn x
    dsimp only [g]
    rw [mul_sum]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => hn j x)
  · dsimp only [g]
    simp only [mul_sum]
    exact tendsto_finsetSum univ fun j _ => front_pointwise a M p w h P hy t₀ j (L j) hW x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end

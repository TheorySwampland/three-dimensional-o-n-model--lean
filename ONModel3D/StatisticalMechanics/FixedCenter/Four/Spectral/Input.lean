module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Combine
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Prediction
import Mathlib.Tactic

/-! The multiscale trace budget in the upper range. A single probability law
for the record is used simultaneously at all the block scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Information
open Record (lattice readings continuous_dyadicAction)
open Precise (Config History posterior record)
open Variance (Tame)
variable {β s h p C D ε : ℝ} {k R : ℕ}
local notation "Λ" => DyadicTorus k
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

open Domination (block cell card_cube Carried size_sq exists_cube_weight block_full)
open Compare (continuous_coordinate abs_coordinate_le response)

open Filter
open Upper (probability slack)
open scoped Topology
variable {u α L : ℝ}

theorem reads_chosen [DecidableEq T] (a b : Fin N) :
    Reads (T := T) a b (fun ω _ => chosen ω) := by
  refine fun ω => ⟨fun _ _ _ => rfl, fun S => ?_, fun _ => Finset.Subset.refl _⟩
  by_cases he : chosen ω = S <;> simp [he]

theorem adaptive_input (hab : a ≠ b) (hβ : 0 < β) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᶠ k : ℕ in atTop, ∀ s h, Pressure.Window β a b k u s h →
      ∀ α ∈ Set.Icc (1:ℝ) 1.6, ∀ {Q : (DyadicTorus k → Bool) → History (DyadicTorus k) N},
        Reads a b Q →
        Rank.Input (probability u α) (slack u) (dyadicAction β a b k s h)
          (fun ω σ => transverse hab (dyadicAction β a b k s h) (Q ω σ) σ) := by
  obtain ⟨D,hD,he⟩ := estimate hab hβ (by norm_num : (0:ℝ) < 0.000001)
  obtain ⟨C,hC,hreg⟩ := Record.exists_regular hab hβ
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (by norm_num : (0:ℝ) < 1/8)),
    eventually_large D, eventually_large (lowPrice N), eventually_price hD,
    eventually_small_exp (lowVariance_pos N hC)] with u hu hu' hd hc huD hz
  change 0 < u at hu
  filter_upwards [eventually_fits hu, Record.eventually_ripple (B := 1) N (pow_pos hu 375)
    (Real.rpow_pos_of_pos hu 12)] with k hf hr s h w α ha Q hQ
  obtain ⟨hp,hp',hp₀,_⟩ := probability_bounds hu hu' ha
  have ht : u^(16:ℝ) ≤ probability u α :=
    (Real.rpow_le_rpow_of_exponent_ge hu w.small (by norm_num : (12:ℝ) ≤ 16)).trans hp₀
  have hr' : Record.ripple N k h ≤ probability u α := by
    simpa only [one_mul] using (hr h w.field).trans hp₀
  exact combine hab hC (hreg k s h w.plane w.sle w.hpos w.upper) hp (by linarith only [hp'])
    w.plane (w.width_le.trans ht) w.hpos ((w.hle hu').trans ht) hr'
    (fun hr => hf hp₀ hr) hD he hd hc (huD hp₀) (hz.trans hp₀) hQ

theorem input (hab : a ≠ b) (hβ : 0 < β) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᶠ k : ℕ in atTop, ∀ s h, Pressure.Window β a b k u s h →
      ∀ α ∈ Set.Icc (1:ℝ) 1.6,
        Rank.Input (probability u α) (slack u) (dyadicAction β a b k s h)
          (fun ω σ => transverse hab (dyadicAction β a b k s h) (chosen ω) σ) := by
  filter_upwards [adaptive_input hab hβ] with u hu
  filter_upwards [hu] with k hk s h w α ha
  exact hk s h w α ha (reads_chosen a b)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Mean
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Gain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Held
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Loss
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Cap
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Control

/-! Split the marked leg on the selected tail. The reflected square
at the origin uses the reading at its actual reflected separation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift

open Collision Filter
open Cloud (spot)
open Lower (mix mixAt)
open Layers (Lowers LowersAt)
open Vertical (Form Bounded splitDiff price priceAt gain separate core weightedAt loss_scale
  scaled_small held_splitDiff held_separate held_core square_split_at square_separate_at)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {Δ c ε m : ℝ} {q : Cycle}

theorem site_error_at (h : SelectedAt ν S z μ Γ q) (hc : 0 < c)
    (o : Bool) (i j : ℕ) (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in sample q 0, ∀ f : Form, Bounded ν z c K p.1.2 f →
      |f (splitDiff o (spot 0 p.1.2) i j p.2) / priceAt Γ p.1.2 p.2| ≤ ε := by
  have ht := scaled_small (defect_limit_at h hc j) (loss_bound_at h hc i) K hε
  filter_upwards [ht,(sample_stage q 0).eventually (held_spot q.main hc),held_site q 0 hc]
    with p hp hs hi f hf
  have hr := hf _ (held_splitDiff hs hi o i j)
  rw [square_split_at h.free z] at hr
  rw [weightedAt,loss_scale] at hp
  apply (sq_le_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs,div_eq_mul_inv,mul_pow]
  apply (mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans
  exact le_trans (le_of_eq (by ring)) hp

theorem split_error_at (h : SelectedAt ν S z μ Γ q) (hc : 0 < c)
    (o : Bool) (i j : ℕ) (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in q.spread, ∀ f : Form, Bounded ν z c K p.2 f →
      |Cloud.sum (mixAt Γ p.1 p.2) (fun l => f (splitDiff o (spot 0 p.2) i j l))| ≤ ε := by
  have ht := sample_iff.mp (site_error_at h hc o i j K hε)
  filter_upwards [q.spread_card_pos,
    q.spread_all (P := fun r a => ∀ l ∈ (Lower.zone 0 r).sites a.2,
      ∀ f : Form, Bounded ν z c K a f →
        |f (splitDiff o (spot 0 a) i j l) / priceAt Γ a l| ≤ ε) ht] with p hp he f hf
  rw [Lower.sum_mix_at, ← sub_zero (Lower.mean _ _)]
  refine Lower.mean_close hp fun r hr => ?_
  rw [sub_zero,Lower.sum_short_at]
  exact Ring.abs_avg_le_of_forall fun l hl => he r hr l hl f hf

theorem reduced_error_at (h : SelectedAt ν S z μ Γ q) (hc : 0 < c)
    (o : Bool) (i j : ℕ) (hl : LowersAt q ν z Γ c i m) (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in q.spread, ∀ f : Form, Bounded ν z c K p.2 f →
      |f (separate o (spot 0 p.2) (mixAt Γ p.1 p.2) i j) -
        m * f (core o (spot 0 p.2) (i-1) (j+1))| ≤ ε := by
  have he : 0 ≠ Lower.image c := by
    intro h0
    have he := congrFun h0 0
    rw [Lower.image_apply,Pi.zero_apply] at he
    linarith only [he,hc]
  have hP := ((Cloud.smooth_spot 0).replicate (j+1)).mono (cluster_le q.main)
  have ht := one_collision_on hP hP (stage_le q.main) h.toSnapshot (w := Lower.wall c) he
  have hb' : ∃ M : ℝ, ∀ᶠ p in q.spread, |gain ν z c p.2 j (spot 0 p.2) (spot 0 p.2)| ≤ M := by
    refine ⟨|reading μ (j+1) 0 (Lower.image c)| + 1,?_⟩
    have hts := (ht.comp q.spread_snd).abs
    simpa only [gain,List.replicate_succ,Lower.wall,Lower.image,Function.comp_apply] using
      hts.eventually_le_const (lt_add_one _)
  have hs := scaled_small hl hb' K hε
  filter_upwards [hs,q.spread_snd.eventually (held_spot q.main hc),held_mix_at q Γ hc]
    with p hp hx hv f hf
  have he' := hf _ ((held_separate hx hv o i j).sub ((held_core hx o (i-1) (j+1)).smul m))
  rw [square_separate_at h.free z, map_sub, map_smul, smul_eq_mul, mul_comm (gain ..)] at he'
  apply (sq_le_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs]
  exact he'.trans hp

theorem site_error (h : Selected ν S z μ Δ q) (hc : 0 < c)
    (o : Bool) (i j : ℕ) (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in sample q Δ, ∀ f : Form, Bounded ν z c K p.1.2 f →
      |f (splitDiff o (spot 0 p.1.2) i j p.2) / price Δ p.1.2 p.2| ≤ ε :=
  site_error_at h.general hc o i j K hε

theorem split_error (h : Selected ν S z μ Δ q) (hc : 0 < c)
    (o : Bool) (i j : ℕ) (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in q.spread, ∀ f : Form, Bounded ν z c K p.2 f →
      |Cloud.sum (mix Δ p.1 p.2) (fun l => f (splitDiff o (spot 0 p.2) i j l))| ≤ ε :=
  split_error_at h.general hc o i j K hε

theorem reduced_error (h : Selected ν S z μ Δ q) (hc : 0 < c)
    (o : Bool) (i j : ℕ) (hl : Lowers q ν z Δ c i m) (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in q.spread, ∀ f : Form, Bounded ν z c K p.2 f →
      |f (separate o (spot 0 p.2) (mix Δ p.1 p.2) i j) -
        m * f (core o (spot 0 p.2) (i-1) (j+1))| ≤ ε :=
  reduced_error_at h.general hc o i j hl K hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Fixed.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A compact family of patch prices controls the physical reading
for every cutoff and yields a local comparison at both widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point)

variable {t s u h K A B : ℝ} {x y : Point 2}

open Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_mem cut_smooth cut_compact cut_zero)
open scoped Topology

variable {F : Frame} {w : Window} {n ε b C : ℝ}
open Final.Raw (reading)
variable {D U R E a : ℝ}

def amplitude (n K A U : ℝ) : Prop :=
  ∀ {t s u h : ℝ} {x : Point 2}, Bench K t s u x → h ∈ Ioc (0:ℝ) (min A (1/100)) →
    ∃ D ∈ Icc (0:ℝ) U,
      (patch A t s u h x).AmplitudeBound (fun y => Cap.window n (atPoint s y)) D

def Prices (F : Frame) (w : Window) (K A E : ℝ) : Prop :=
  ∀ {t s u h : ℝ} {x : Point 2}, Bench K t s u x → h ∈ Ioc (0:ℝ) (min A (1/100)) →
    let P := patch A t s u h x
    let B := Gate.scale t s u x
    P.FixedBound F w B (Patch.mark P B) E

set_option maxHeartbeats 800000 in
theorem spatial (e : Ready F w) (H : WindowBound n) (a : Side K A)
    (hm : amplitude n K A U) (hk : Circle K s n)
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (hε : 0 < ε)
    (hh : h ∈ Ioc (0:ℝ) (min A (1/100))) (hd : h ≤ H.δ) :
    Continuous (value F w t s ε n h u) := by
  refine on_circle (f := value F w t s ε n h u) hk.high a.positive ?_ ?_
  · intro x hx
    exact hk.support x (fun hx' => hx (by simp only [value,Lattice.outer,hx',zero_mul]))
  intro x hx
  have he : Bench K t s u x := ⟨hk.high,ht,hk.curve,hu,hx⟩
  obtain ⟨_,_,hD⟩ := hm he hh
  let P := patch A t s u h x
  change Continuous (fun v : Point 2 => cut (1/32) v * value F w P.t P.s ε n P.h P.u (P.source v))
  exact section_continuous (P := P) e (he.patch a hh) hε H hd hD

theorem integrable (hk : Circle K s n) (hv : Continuous (value F w t s ε n h u)) :
    Integrable (value F w t s ε n h u) := by
  refine hv.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Point 2) (K/2)) fun x hx => ?_)
  rw [mem_closedBall,dist_zero_right]
  exact (hk.active hx).2

theorem cut_integrable {f : Point 2 → ℝ} (hc : Continuous f) (x : Point 2) (A : ℝ) :
    Integrable (fun v : Point 2 => cut (1/32) v * f (x+A • v)) := by
  have hh : Continuous (fun v : Point 2 => f (x+A • v)) := by fun_prop
  exact ((cut_smooth _).continuous.mul hh).integrable_of_hasCompactSupport
    ((cut_compact (by norm_num : (0:ℝ) < 1/32)).mul_right)

theorem patch_estimate :
    ∃ C > (0:ℝ), ∀ {F : Frame} {w : Window} {K E U A t s ε n h b u : ℝ},
      Ready F w → ∀ H : WindowBound n, Side K A → amplitude n K A U →
      Circle K s n → t ∈ Icc (0:ℝ) 1 → u ∈ Icc (0:ℝ) 1 → 0 < ε →
      h ∈ Ioc (0:ℝ) (min A (1/100)) → h ≤ H.δ → b ∈ Ioc (0:ℝ) h →
      0 ≤ E → Prices F w K A E → ∀ x : Point 2, ‖x‖ ∈ Icc K⁻¹ K →
        |∫ v : Point 2, cut (1/32) v *
          (value F w t s ε n b u (x+A • v) - value F w t s ε n h u (x+A • v))| ≤
            cost K A C U * h^(7/8:ℝ) * E := by
  obtain ⟨C,hC,hc⟩ := Tile.local_comparison
  refine ⟨C,hC,?_⟩
  intro F w K E U A t s ε n h b u e H a hm hk ht hu hε hh hd hb he hp x hx
  have ht' : Bench K t s u x := ⟨hk.high,ht,hk.curve,hu,hx⟩
  have hv := ht'.patch a hh
  obtain ⟨D,hD,hD'⟩ := hm ht' hh
  have h₁ := spatial e H a hm hk ht hu hε hh hd
  have h₂ := spatial e H a hm hk ht hu hε ⟨hb.1,hb.2.trans hh.2⟩ (hb.2.trans hd)
  have hw := hc hv rfl e.free e.smooth e.scalar e.cutoff hε (clear H hd) he (hp ht' hh) hD' hb
  simp only [mul_sub]
  rw [integral_sub (cut_integrable h₂ x A) (cut_integrable h₁ x A),abs_sub_comm]
  exact hw.trans (price ht' a.positive hh.1 hC hD he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed
end

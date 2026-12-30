module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A rotation preserving the disk transports the two light factors
and their conjugates. Thus every horizontal direction has the
same commutator input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone

open UniqueCFT.Geometry.Wedge (Point Translation Motion boost conjugate)
open UniqueCFT.Modular.Inclusion (Ground boostAt boostAt_eq)
open UniqueCFT.Diamond.Domain (TubeAxis)
open UniqueCFT.Entropy.Pressure (heat)
open Thermal.Dose.Transport.Physical (inversion scaling disk heats)
open Axis.Dilation (Space Speed Continues along along_apply unit)
open Real (exp log)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {A B : TubeAxis H} {u v : Point} {s t r : ℝ}

open UniqueCFT.Cap (rotate)
open UniqueCFT.Geometry.Wedge (ofSpaceTime)
open UniqueCFT.Geometry.Pulse (plane)
open Axis.Dilation (Future core_open core_rotate rotate_smul rotate_apply)
open Equator.Quiet.Level.Corner (Circles)
open Thermal.Dose.Transport.Physical (unitRadial mirror_transport disk_standard)

theorem turned_sum (θ : ℝ) : rotate θ plusRay + rotate θ minusRay = unit := by
  ext <;> simp only [rotate_apply,plusRay,minusRay,unit,ofSpaceTime,Prod.fst_add,Prod.snd_add] <;>
    ring

theorem turned_sub (θ : ℝ) : rotate θ plusRay - rotate θ minusRay =
    plane ⟨Real.sin θ,Real.cos θ⟩ := by
  ext <;> simp only [rotate_apply,plusRay,minusRay,plane,ofSpaceTime,Prod.fst_sub,Prod.snd_sub] <;>
    ring

variable (S : Space G T V) (h : Speed G T) {θ : ℝ}

include S

theorem turn_heat (ha : Continues A (along T u)) (hb : Continues B (along T (rotate θ u)))
    (hs : 0 ≤ s) (x : H) : V θ (heat A s x) = heat B s (V θ x) := by
  refine motion_heat _ (fun t y => ?_) hs x
  rw [ha,hb,along_apply,along_apply,(S.turn θ).translate,rotate_smul]

theorem turn_flip (θ : ℝ) (x : H) : (inversion h).act (V θ x) = V θ ((inversion h).act x) := by
  have hm := (S.turn θ).image _ (core_open 1)
  rw [core_rotate] at hm
  exact mirror_transport (disk_standard h one_pos) (disk_standard h one_pos)
    (S.turn θ).vacuum hm x

theorem turn_dual (ha : Continues A (along T u)) (hb : Continues B (along T (rotate θ u)))
    (hs : 0 ≤ s) (x : H) :
    V θ (dual (inversion h) (heat A) s x) = dual (inversion h) (heat B) s (V θ x) := by
  rw [dual,dual,UniqueCFT.Entropy.PulseWord.Algebra.Conjugation.push_apply,
    UniqueCFT.Entropy.PulseWord.Algebra.Conjugation.push_apply,turn_flip S h,
    ← turn_flip S h,turn_heat S ha hb hs]

theorem all_angles (hc : Circles G) (hl : Levels (unitRadial (inversion h) (scaling h)
    (heat S.clock))) (θ : ℝ) :
    ∃ C D : TubeAxis H,
      Continues C (along T (rotate θ plusRay)) ∧ Continues D (along T (rotate θ minusRay)) ∧
      Direction (inversion h) (scaling h) (heat S.clock) (heat C) (heat D) := by
  have hp : Future T plusRay := by
    convert S.future_null 0 using 1
    ext <;> norm_num [plusRay,rotate_apply,ofSpaceTime]
  have hn : Future T minusRay := S.future_minus
  obtain ⟨C,hC⟩ := S.future_turn hp θ
  obtain ⟨D,hD⟩ := S.future_turn hn θ
  obtain ⟨A,hA⟩ := hp
  obtain ⟨B,hB⟩ := hn
  have hw := base_direction h S hc hl (A := A) (B := B) hA hB
  have hc' : Continues C (along T (rotate θ plusRay)) := hC
  have hd' : Continues D (along T (rotate θ minusRay)) := hD
  have hf := split_clock hc' hd' (C := S.clock) (by rw [turned_sum]; exact S.clock_continues)
  have hs : ∀ s > 0, ∀ t > 0, ∀ x,
      heat C s (dual (inversion h) (heat D) t x) =
        dual (inversion h) (heat D) t (heat C s x) := by
    intro s hs t ht x
    obtain ⟨y,rfl⟩ := (V θ).surjective x
    have hu := turn_heat S (A := A) hA hc' hs.le
    have hv := turn_dual S h (A := B) hB hd' ht.le
    rw [← hv,← hu,hw.forward _ hs _ ht,hv,hu]
  exact ⟨C,D,hc',hd',heats h S,hl,hf,scales_heat S h hc',scales_heat S h hd',hs,
    opposite_commutes hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end

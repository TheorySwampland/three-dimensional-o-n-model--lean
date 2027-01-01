module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Definition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Algebra of moving amplitudes with a common polynomial
price for their values and for their Lipschitz constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Band

variable {V : Type*} [NormedAddCommGroup V]

namespace Regular

variable {f g : Chart → Point 2 → V}

theorem fixed {a : Chart → V} {P : ℝ → ℝ} (hp : Moderate P)
    (h : ∀ p : Chart, ‖a p‖ ≤ P p.R) : Regular (fun p _ => a p) := by
  refine ⟨P,hp,fun p => ⟨fun _ _ => h p,fun y _ z _ => ?_⟩⟩
  rw [sub_self,norm_zero]
  exact mul_nonneg (nonnegative hp p) (norm_nonneg _)

theorem const (c : V) : Regular (fun _ _ => c) :=
  fixed (Moderate.constant (norm_nonneg c)) fun _ => le_rfl

theorem neg (hf : Regular f) : Regular (fun p y => -f p y) := by
  obtain ⟨P,hp,h⟩ := hf
  exact ⟨P,hp,fun p => ⟨fun y hy => by rw [norm_neg]; exact (h p).1 _ hy,
    fun y hy z hz => by rw [neg_sub_neg,norm_sub_rev]; exact (h p).2 _ hy _ hz⟩⟩

theorem add (hf : Regular f) (hg : Regular g) : Regular (fun p y => f p y + g p y) := by
  obtain ⟨P,hp,h⟩ := hf
  obtain ⟨Q,hq,k⟩ := hg
  refine ⟨_,hp.add hq,fun p => ⟨fun y hy =>
    (norm_add_le ..).trans (add_le_add ((h p).1 _ hy) ((k p).1 _ hy)),?_⟩⟩
  intro y hy z hz
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le ..).trans (add_le_add ((h p).2 _ hy _ hz) ((k p).2 _ hy _ hz))

theorem sub (hf : Regular f) (hg : Regular g) : Regular (fun p y => f p y - g p y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem smul [NormedSpace ℝ V] {a : Chart → Point 2 → ℝ} (ha : Regular a)
    (hf : Regular f) : Regular (fun p y => a p y • f p y) := by
  obtain ⟨P,hp,h⟩ := ha
  obtain ⟨Q,hq,k⟩ := hf
  refine ⟨_,(hp.mul hq).add (hp.mul hq),fun p => ?_⟩
  have hp₀ := nonnegative hp p
  have hq₀ := nonnegative hq p
  constructor
  · intro y hy
    rw [norm_smul]
    exact (mul_le_mul ((h p).1 _ hy) ((k p).1 _ hy) (norm_nonneg _) hp₀).trans
      (le_add_of_nonneg_right (mul_nonneg hp₀ hq₀))
  intro y hy z hz
  rw [show a p y • f p y - a p z • f p z =
    a p y • (f p y - f p z) + (a p y - a p z) • f p z by rw [smul_sub,sub_smul]; abel]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul ((h p).1 _ hy) ((k p).2 _ hy _ hz) (norm_nonneg _) hp₀)
    (mul_le_mul ((h p).2 _ hy _ hz) ((k p).1 _ hz) (norm_nonneg _)
      (mul_nonneg hp₀ (norm_nonneg _)))).trans_eq (by ring)

theorem mul {a b : Chart → Point 2 → ℝ} (ha : Regular a) (hb : Regular b) :
    Regular (fun p y => a p y * b p y) := ha.smul hb

theorem pow {a : Chart → Point 2 → ℝ} (ha : Regular a) (k : ℕ) :
    Regular (fun p y => a p y ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (const (1:ℝ))
  | succ k ih => simpa only [pow_succ] using ih.mul ha

end Regular

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

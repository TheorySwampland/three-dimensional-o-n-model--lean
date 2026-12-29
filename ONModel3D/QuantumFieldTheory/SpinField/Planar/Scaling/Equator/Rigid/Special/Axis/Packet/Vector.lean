module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane.Wave
import Mathlib.Tactic.Linarith

/-! Positive frequency packets in the reference Hilbert space up to the edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set Spectral
open scoped ContDiff Topology

variable {g : ℝ → ℝ} {q : ℝ} {z : ℂ}

open Classical in
def vector (q : ℝ) (g : ℝ → ℝ) (z : ℂ) : Plane.H q :=
  if h : MemLp (fun x : ℝ => value g (z*x)) 2 (weight q) then h.toLp _ else 0

theorem major (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hp : tsupport g ⊆ Ioi 0) {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ → ℝ, MemLp B 2 (weight q) ∧ ∀ z : ℂ, 0 ≤ z.im → r ≤ ‖z‖ →
      ∀ x : ℝ, 0 < x → ‖value g (z*x)‖ ≤ B x ∧ ‖tangent g z x‖ ≤ B x := by
  obtain ⟨k,hk⟩ := exists_nat_gt q
  obtain ⟨C,_,hb⟩ := envelope hg hc hp hr k
  exact ⟨_,(tail_mem hq (show q < 2*(k:ℝ) by linarith)).const_mul C,hb⟩

theorem vector_value (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hp : tsupport g ⊆ Ioi 0) (hi : 0 ≤ z.im) (hn : z ≠ 0) :
    ⇑(vector q g z) =ᵐ[weight q] fun x => value g (z*x) := by
  obtain ⟨B,hB,hb⟩ := major hq hg hc hp (norm_pos_iff.mpr hn)
  have hm : MemLp (fun x : ℝ => value g (z*x)) 2 (weight q) := by
    refine hB.of_le ((continuous hg.continuous hc).comp
      (continuous_const.mul continuous_ofReal)).aestronglyMeasurable ?_
    exact (positive q).mono fun x hx => (hb _ hi le_rfl x hx).1.trans (Real.le_norm_self _)
  rw [vector,dite_eq_left hm]
  exact hm.coeFn_toLp

theorem vector_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {u : ι → ℂ}
    (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hp : tsupport g ⊆ Ioi 0) (hi : 0 ≤ z.im) (hn : z ≠ 0)
    (hu : ∀ᶠ i in l, 0 ≤ (u i).im) (ht : Tendsto u l (𝓝 z)) :
    Tendsto (fun i => vector q g (u i)) l (𝓝 (vector q g z)) := by
  have hr := half_pos (norm_pos_iff.mpr hn)
  obtain ⟨B,hB,hb⟩ := major hq hg hc hp hr
  have h := hu.and (ht.norm.eventually_const_lt (half_lt_self (norm_pos_iff.mpr hn)))
  refine Plane.tendsto (f := fun i x => value g (u i*x)) ?_
    (vector_value hq hg hc hp hi hn) (hB.add hB).integrable_sq ?_ ?_
  · exact h.mono fun i hi' => vector_value hq hg hc hp hi'.1 (norm_pos_iff.mp (hr.trans hi'.2))
  · filter_upwards [h] with i h'
    filter_upwards [positive q] with x hx
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans
      (add_le_add (hb _ h'.1 h'.2.le x hx).1
        (hb _ hi (half_le_self (norm_nonneg _)) x hx).1)) 2
  exact .of_forall fun x =>
    (continuous hg.continuous hc).continuousAt.tendsto.comp (ht.mul_const (x:ℂ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Moving
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Tie.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Tie.Near
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! To allow a repeated pair on the right, compare with two words in
which one of its labels has moved to a nearby fixed point. Exchanging
the two signs and applying the same argument again handles repetition
on both sides. No separation is imposed at the finite mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate

open Scaling Scaling.Collision Filter QFTInfra.Foundation
open Gram (f g)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {ι : Type*} {L : Filter ι} {k : ι → ℕ} {P Q : Pair} {A B : ι → Pair}

private theorem extend (h : Quad.Data ν S z μ Δ α) (hk : Tendsto k L atTop)
    (ha : Tendsto A L (𝓝 P))
    (hs : ∀ {R : Pair} {Y : ι → Pair}, Quad.Cross P.1 P.2 R.1 R.2 → R.1 ≠ R.2 →
      Tendsto Y L (𝓝 R) → Tendsto (fun i => f (Gram.read ν z (k i)) (A i) (Y i)) L
        (𝓝 (Quad.F ν z P.1 P.2 R.1 R.2)))
    (hi : Quad.Cross P.1 P.2 Q.1 Q.2) (hb : Tendsto B L (𝓝 Q)) :
    Tendsto (fun i => f (Gram.read ν z (k i)) (A i) (B i)) L
      (𝓝 (Quad.F ν z P.1 P.2 Q.1 Q.2)) := by
  by_cases hq : Q.1 = Q.2
  · obtain ⟨u,v⟩ := Q
    change u = v at hq
    subst v
    rw [show Quad.F ν z P.1 P.2 (u,u).1 (u,u).2 = 0 by simp [Quad.F]]
    apply tendsto_order.2
    refine ⟨fun _ hy => Eventually.of_forall fun i => hy.trans_le (Tie.nonneg h _ _ _), ?_⟩
    intro ε he
    have hx : P.1 ≠ u := hi.1
    have hy : P.2 ≠ u := hi.2.2.1
    obtain ⟨w,hw,hv,hu,ht⟩ := Tie.near h hx hy he
    have hw' : Tendsto (fun _ : ι => w) L (𝓝 w) := tendsto_const_nhds
    have hl := hs (R := (w,u)) ⟨hw,hx,hv,hy⟩ hu.symm (hw'.prodMk_nhds hb.snd_nhds)
    have hr := hs (R := (u,w)) ⟨hx,hw,hy,hv⟩ hu (hb.fst_nhds.prodMk_nhds hw')
    have h₁ := moving_g h hk hx ha.fst_nhds hb.fst_nhds
    have h₂ := moving_g h hk hx ha.fst_nhds hb.snd_nhds
    have hg := moving_g h hk hw ha.fst_nhds hw'
    have hlt := ((hl.mul h₁).add (hr.mul h₂)).eventually_lt (hg.const_mul ε) ht
    filter_upwards [hlt, hg.eventually_const_lt (powerKernel_pos Δ hw)] with i hlt' hpos
    exact (mul_lt_mul_iff_of_pos_right hpos).mp
      ((Tie.triangle h (k i) (A i) (B i) w).trans_lt hlt')
  exact hs hi hq hb

theorem moving_tie (h : Quad.Data ν S z μ Δ α) (hk : Tendsto k L atTop)
    (hi : Quad.Cross P.1 P.2 Q.1 Q.2) (ha : Tendsto A L (𝓝 P)) (hb : Tendsto B L (𝓝 Q)) :
    Tendsto (fun i => f (Gram.read ν z (k i)) (A i) (B i)) L
      (𝓝 (Quad.F ν z P.1 P.2 Q.1 Q.2)) := by
  refine extend h hk ha ?_ hi hb
  intro R Y hc hR hy
  have hc' : Quad.Cross R.1 R.2 P.1 P.2 :=
    ⟨hc.1.symm, hc.2.2.1.symm, hc.2.1.symm, hc.2.2.2.symm⟩
  rw [Quad.swap h hc]
  refine (extend h hk hy ?_ hc' ha).congr fun i => Tie.swap ν z _ _ _
  intro T Z ht hT hz
  exact moving_f h hk (ht.nodup hR hT) hy hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate

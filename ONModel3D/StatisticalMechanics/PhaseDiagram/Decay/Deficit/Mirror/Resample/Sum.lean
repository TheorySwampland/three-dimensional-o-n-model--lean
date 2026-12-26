module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Resample.Chart

/-! Factoring the original mark sum into fixed base marks and signed translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Resample

open Finset

variable {ι Λ α : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
  {U : ι → Finset Mark} {C W : ι → Mark → ℝ} {D : Finset ι} {e : Λ ↪ ι}
  {z : ι → Mark} {u : Λ → α}

namespace Chart

variable {Q : Chart Λ α}

theorem Valid.pack (h : Q.Valid e D U C W) (hz : z ∈ sample U D)
    (hn : (∏ i ∈ D, C i (z i)) ≠ 0) :
    Q.reset e z ∈ Q.bases e U D ∧ Q.choose e z ∈ Fintype.piFinset Q.nodes ∧
      Q.draw e (Q.reset e z) (Q.choose e z) = z := by
  have hv (l) := h.forward l _ ((mem_sample.1 hz).1 _ (h.inside l))
    (fun he => hn (prod_eq_zero (h.inside l) he))
  refine ⟨mem_bases.2 ⟨h.mem_change hz ?_ (fun i hi => Q.reset_away e z hi),?_⟩,
    Fintype.mem_piFinset.2 (fun l => (hv l).2.2.1),?_⟩
  · intro l
    rw [reset_at]
    exact (hv l).1
  · intro l
    rw [reset_at]
    exact (hv l).2.1
  · funext i
    by_cases hi : i ∈ univ.map e
    · obtain ⟨l,_,rfl⟩ := mem_map.1 hi
      rw [draw_at, reset_at]
      exact (hv l).2.2.2
    · rw [draw_away _ _ _ _ hi, reset_away _ _ _ hi]

theorem Valid.unpack (h : Q.Valid e D U C W) (hz : z ∈ Q.bases e U D)
    (hu : u ∈ Fintype.piFinset Q.nodes) (hn : Q.coeff e z u ≠ 0) :
    Q.draw e z u ∈ sample U D ∧ Q.reset e (Q.draw e z u) = z ∧
      Q.choose e (Q.draw e z u) = u := by
  obtain ⟨hz,hp⟩ := mem_bases.1 hz
  have hv (l) := h.reverse l _ ((mem_sample.1 hz).1 _ (h.inside l)) (hp l) _
    (Fintype.mem_piFinset.1 hu l) (fun he => hn (prod_eq_zero (mem_univ l) he))
  refine ⟨h.mem_change hz ?_ (fun i hi => Q.draw_away e z u hi),?_,?_⟩
  · intro l
    rw [draw_at]
    exact (hv l).1
  · funext i
    by_cases hi : i ∈ univ.map e
    · obtain ⟨l,_,rfl⟩ := mem_map.1 hi
      rw [reset_at,draw_at]
      exact (hv l).2.1
    · rw [reset_away _ _ _ hi,draw_away _ _ _ _ hi]
  · funext l
    rw [choose,draw_at]
    exact (hv l).2.2

theorem Valid.weights (h : Q.Valid e D U C W) (hz : z ∈ Q.bases e U D)
    (hu : u ∈ Fintype.piFinset Q.nodes) :
    ∏ i ∈ D, C i (Q.draw e z u i) = (∏ i ∈ D, W i (z i)) * Q.coeff e z u := by
  rw [← prod_sdiff h.sub, ← prod_sdiff h.sub (f := fun i => W i (z i)), prod_map, prod_map, mul_assoc]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) ?_
  · rw [h.aside _ (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2, draw_away _ _ _ _ (mem_sdiff.1 hi).2]
  · rw [coeff, ← prod_mul_distrib]
    refine prod_congr rfl fun l _ => ?_
    rw [draw_at]
    exact h.factor l _ ((mem_sample.1 (mem_bases.1 hz).1).1 _ (h.inside l))
      ((mem_bases.1 hz).2 l) _ (Fintype.mem_piFinset.1 hu l)

theorem Valid.sum (h : Q.Valid e D U C W) (F : (ι → Mark) → ℝ) :
    ∑ z ∈ sample U D, (∏ i ∈ D, C i (z i)) * F z =
      ∑ z ∈ Q.bases e U D, (∏ i ∈ D, W i (z i)) *
        ∑ u ∈ Fintype.piFinset Q.nodes, Q.coeff e z u * F (Q.draw e z u) :=
  split_sum _ _ _ _ _ _ _ _ _ (fun _ hz => h.pack hz)
    (fun _ hz _ hu hn => h.unpack hz hu (right_ne_zero_of_mul hn))
    (fun _ hz _ hu => h.weights hz hu) F

end Chart

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Resample
end

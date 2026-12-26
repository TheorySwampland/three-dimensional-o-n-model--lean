module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Tame

/-! The centered contribution of a later visit has zero mean against a reading fixed by earlier coins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] [DecidableEq T] {R m : ℕ}

variable {V : Test T C R m} {ω : Tape T R} {z : Sample T C}

namespace Test.Valid

variable {i j : Slot T R} {k l : Fin (m+1)} {u v : Position T}

theorem positive (hV : V.Valid) (i : Slot T R) : 0 < V.price i := hV.plan.1 _

theorem stop_flip (hV : V.Valid) (ω : Tape T R) (i : Slot T R) :
    V.stop (Scan.flip V.plan i ω) i = V.stop ω i ∧
    V.center (Scan.flip V.plan i ω) i = V.center ω i ∧
    V.charge (Scan.flip V.plan i ω) i = V.charge ω i :=
  hV.causal i _ ω fun _ h => bit_flip_ne _ _ _ h.ne

theorem sum_multiplier (hV : V.Valid) (i : Slot T R) (g : Tape T R → ℝ)
    (hg : ∀ ω, g (Scan.flip V.plan i ω) = g ω) :
    ∑ ω, pathMass V.plan.p ω * (V.multiplier ω i * g ω) = 0 := by
  have hp := hV.positive i
  have hu (ω) : pathMass V.plan.p ω * (V.multiplier ω i * g ω) =
      1 / V.price i * (pathMass V.plan.p ω * (if V.plan.bit ω i then g ω else 0)) -
      pathMass V.plan.p ω * g ω := by unfold multiplier; split <;> ring
  simp_rw [hu]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_pathMass_of_flip V.plan i g hg,
    ← mul_assoc, one_div, show V.plan.p (stage i) = V.price i from rfl,inv_mul_cancel₀ hp.ne',one_mul,sub_self]

theorem sum_delta (hV : V.Valid) (i : Slot T R) (z : Sample T C) (g : Tape T R → ℝ)
    (hg : ∀ ω, g (Scan.flip V.plan i ω) = g ω) :
    ∑ ω, pathMass V.plan.p ω * (V.delta ω i z * g ω) = 0 := by
  simp only [delta, mul_assoc (V.multiplier _ _)]
  refine hV.sum_multiplier i _ fun ω => ?_
  rw [hg,(hV.stop_flip ω i).1,(hV.stop_flip ω i).2.1]

theorem unbiased (hV : V.Valid) (z : Sample T C) :
    ∑ ω, pathMass V.plan.p ω * V.guess ω z = V.target z := by
  simp only [guess, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [← Finset.sum_mul,sum_pathMass,one_mul,Finset.sum_comm, add_eq_left]
  exact Finset.sum_eq_zero fun i _ => by
    simpa only [mul_one] using hV.sum_delta i z (fun _ => 1) (fun _ => rfl)

theorem earlier_act (hV : V.Valid) (ω : Tape T R) {d : Index T R m} (hd : d < start i 0) :
    (V.scheme (Scan.flip V.plan i ω)).act d = (V.scheme ω).act d := by
  rcases split_index d with ⟨j,k,rfl⟩|⟨u,k,rfl⟩
  · have hj := (start_lt.mp hd).resolve_right fun h => Fin.not_lt_zero _ h.2
    have h := (hV.causal j (Scan.flip V.plan i ω) ω fun s hs =>
      bit_flip_ne _ _ _ (hs.trans hj).ne).1
    rw [act_start,act_start,pick,pick,h,bit_flip_ne _ _ _ hj.ne]
  · exact (not_lt_of_ge (start_lt_last i u 0 k).le hd).elim

end Test.Valid

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end

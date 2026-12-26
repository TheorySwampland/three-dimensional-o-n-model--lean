module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Account.Definition

/-! The past of the triangular scheme is precisely the set of pendant
coordinates read by the physical scan. Decisions and predictions are
constant when those rows and the earlier coins are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account

open MeasureTheory LeeYang PhaseDiagram Moderate Moderate.Sweep Scan Trial
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped Classical

variable {N : ℕ+} {k R m : ℕ}
local notation "T" => DyadicTorus k

namespace Setup
variable (B : Setup N k R m)

variable (ω : Tape (DyadicTorus k) (R+1)) (i : Slot (DyadicTorus k) (R+1))

theorem past_eq (z : B.Space) :
    B.test.past ω i z = pre B.hab B.H B.P ω i (lift B.hab z) := by
  ext v
  rw [Test.past, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  simp only [pre, mem_read,
    Test.pick, Test.place, test, stop, Set.mem_ofPred_eq, picked]
  exact exists_congr fun _ => and_congr_right' (and_congr_left' eq_comm)

theorem past_stop (z : B.Space) (hz : z ∈ B.stop ω i) :
    .inr (B.P.site i) ∉ B.test.past ω i z := by
  rw [B.past_eq]
  exact Scan.pending B.hab B.H B.P ω (lift B.hab z)
    ((accept_iff B.hab B.H B.P ω (lift B.hab z) i).mp hz).1

theorem agree (ω' : Tape T (R+1)) (σ τ : Vertex T → Spin N)
    (hw : ∀ j < i, B.P.bit ω j = B.P.bit ω' j)
    (hs : ∀ v ∈ pre B.hab B.H B.P ω i σ, spinProj B.a B.b (σ v) = spinProj B.a B.b (τ v)) :
    (accept B.hab B.H B.P ω' τ i ↔ accept B.hab B.H B.P ω σ i) ∧
      ∀ f, B.observe ω' i f τ = B.observe ω i f σ := by
  obtain ⟨hp, _, ha⟩ := earlier B.hab B.H B.P ω σ ω' τ i hw hs
  refine ⟨ha, fun f => ?_⟩
  simp only [observe, pre, hp]
  exact Record.known_look B.hab σ τ hs

theorem knows (z z' : B.Space)
    (he : ∀ v ∈ B.test.past ω i z, ∀ k, z (v,k) = z' (v,k)) :
    (z ∈ B.stop ω i ↔ z' ∈ B.stop ω i) ∧ B.test.center ω i z = B.test.center ω i z' := by
  rw [B.past_eq] at he
  have h := B.agree ω i ω (lift B.hab z) (lift B.hab z') (fun _ _ => rfl)
    (fun v hv => congrArg _ (lift_congr B.hab (he v hv)))
  have ht : z ∈ B.stop ω i ↔ z' ∈ B.stop ω i := h.1.symm
  refine ⟨ht, ?_⟩
  by_cases hz : z ∈ B.stop ω i
  · simp only [test, Set.indicator_of_mem hz, Set.indicator_of_mem (ht.mp hz), x, d, h.2]
  · simp only [test, Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt ht.mpr hz)]

theorem causal (ω' : Tape T (R+1)) (hw : ∀ j < i, B.P.bit ω j = B.P.bit ω' j) :
    B.test.stop ω i = B.test.stop ω' i ∧ B.test.center ω i = B.test.center ω' i ∧
      B.test.charge ω i = B.test.charge ω' i := by
  have hv (z : B.Space) := B.agree ω i ω' (lift B.hab z) (lift B.hab z) hw (fun _ _ => rfl)
  have he : B.stop ω i = B.stop ω' i := Set.ext fun z => (hv z).1.symm
  refine ⟨he, ?_, ?_⟩
  · simp only [test, he]
    exact congrArg _ (funext fun z => congrArg₂ (· / ·)
      ((hv z).2 _).symm ((hv z).2 _).symm)
  · simp only [test, he]
    exact congrArg _ (funext fun z => congrArg₂ (· / ·)
      (congrArg (· ^ 2) ((hv z).2 _).symm) ((hv z).2 _).symm)

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account
end

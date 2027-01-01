module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Vacancy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Bill

/-! Launch the measured attachment sum and compare with the numerator at the empty support, leaving the pressure unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal


open Reference Finset
open Acceleration.Register
open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value capacity
  grid seedRegister firstRegister remaining)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open Attach (starts sumRate)
open scoped Classical Topology
open Real (exp log)
open Filter Metric

variable {m j n N k : ℕ} {H r u δ s B c v κ C y : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M W : Finset Site}
    {w : ℕ → Finset Site → ℂ}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ}

omit [Fintype A] [Nonempty A] in
set_option maxHeartbeats 1200000 in
theorem Bill.paid (h : Bill m H U N Z M t g f w κ v B y)
    (geo : Geometry m H r u δ) (hy : 1 ≤ y) (hb : 0 ≤ B) (hm : M.card ≤ k)
    (hv : sumRate (capacity H) (y*v) 0 (N+1) ≤ 1) :
    Paid B y k (sumRate (capacity H) (y*v) 0 (N+1))
      (evaluate t f Z.zone / evaluate t g Z.zone) (f ∅) := by
  let R := seedRegister m M
  let a := fun W => refundAt κ W * Packet.value H (pieces (lattice H) Z.zone)
    (remaining Z h.nonneg R W)
    (Packet.restore t (read g)) (Packet.restore t (inserted f W))
  let b := fun W => refundAt κ W * f W
  have hx : evaluate t f Z.zone / evaluate t g Z.zone =
      ∑ W ∈ starts (grid Z.zone h.nonneg) R Z.zone, (∏ _i ∈ W, ((κ:ℂ)*t)) * a W := by
    rw [organize h.nonneg Z R t f,all h.nonneg t _ g,sum_div]
    refine sum_congr rfl fun W _ => ?_
    dsimp only [a]
    rw [first_refund h.first W _ _,Packet.value,mul_div_assoc]
  have hk : R.count (N+1) 0 ≤ k := by
    rw [Register.first]
    exact (Packet.seed_count ..).trans hm
  rw [show f ∅ = b ∅ by simp [b,refundAt]]
  refine paid_step (R := R) (S := Z.zone) (U := fun i => {i})
    (Y := fun i => {Block.index 0 m i}) (d := fun _ => 1)
    (w := fun _ => ((κ:ℂ)*t)) (f := a) (g := b)
    (Nat.succ_pos _) (Packet.grid_capacity Z.zone h.nonneg) h.positive hy hv hk
    (by simp) (by simp) ?_ hx ?_
  · intro x
    have he : exp 2 * ‖(κ:ℂ)*t‖ ≤ v := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.first,← mul_assoc]
      exact h.cost
    simp only [Nat.cast_one,mul_one,pow_zero]
    refine le_trans (le_of_eq ?_) ((Attach.single_budget Z.zone x ((κ:ℂ)*t)).trans he)
    refine sum_congr ?_ (fun _ _ => rfl)
    ext
    simp only [mem_filter,mem_singleton]
  intro W hW hw j ht hc
  refine paid_tail (h.tail geo hy hb (W := W) (mem_filter.mpr ⟨mem_powerset.mpr hW,hw⟩))
    le_rfl h.positive hy ht ?_
  have hh : firstRegister (seedRegister m M) m W = Joining.Precision.Partition.next R 0
      (@Finset.biUnion Site Site (fun a b => Classical.propDecidable (a = b)) W
        fun i => {Block.index 0 m i}) := by
    apply congrArg (Joining.Precision.Partition.next R 0)
    ext
    simp only [mem_biUnion,mem_singleton]
  rw [hh]
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end

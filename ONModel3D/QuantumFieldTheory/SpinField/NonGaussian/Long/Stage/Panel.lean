module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Stage.Outgoing
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Window

/-! Compare the entire observation panel to the actual parent cell at entrance. This bounds the first few screens without paying any price for the older gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
open Bridge Height.Crossing Threshold
open scoped Classical
namespace Stage

variable {Λ : Finset Site} {a b x : ↥Λ} {z : Stage Λ} {q : ↥Λ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {V c M ρ ε U : ℝ} {u j ℓ B : ℕ}
local notation "G" => freeGraph betaChi_pos.le Λ

open Local (Intact LowerRow)
open Bridge.Prediction (Shrink)
variable {d : ℝ} {N L : ℕ}

structure Full (z : Stage Λ) (d : ℝ) : Prop where
  cells : ∀ x ∈ z.ends, (z.parentSet x).card = (2^z.s.v)^3
  panel : ∀ x ∈ z.ends, ∀ q, z.Fresh x q → (z.layer x).Inner q ∧ LowerRow d q z.s.v x.val

theorem Fresh.intact (h : z.Fresh x q)
    (hT : z.ends = Crossing.ends Λ L (2^N)) (hR : Local.Room Λ L N B)
    (hx : x ∈ z.ends) (hv : z.s.v ≤ N) (hK : (B:ℝ)+1 ≤ z.K) :
    Intact q x.val (B*2^z.s.v) :=
  ⟨hR.1,hR.sub (hT ▸ hx) hv,h.1,h.2.1,fun i hi => h.2.2 i (Local.centered hi hK)⟩

def Mean (ν : ProbabilityMeasure (SpinConfiguration 2)) (d : ℝ) (v : ℕ) :=
  ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {x}, q ≤ 1 →
    Relative.Pristine ν q (Prediction.observedSites Λ (Relative.Probe.frame x v)) →
      LowerRow d q v x

theorem full (hν : IsFreeBoundaryState betaChi ν) (hB : Shrink ν B)
    (hT : z.ends = Crossing.ends Λ L (2^N)) (hR : Local.Room Λ L N (B*16))
    (hv : z.s.v ≤ N) (hK : (↑(B*16:ℕ):ℝ)+1 ≤ z.K) (hm : Mean ν d z.s.v) :
    z.Full d := by
  have h₁ : 1 ≤ B*16 := by have := hB.1; omega
  constructor
  · intro x hx
    have hc := Local.cell_points (s := z.s) (hT ▸ hx : x ∈ Crossing.ends Λ L (2^N)) hv
      ((Prediction.region_mono x.val (Nat.le_mul_of_pos_left (2^z.s.v) h₁)).trans
        (hR.sub (hT ▸ hx) hv))
    rw [parentSet,hT]
    exact Local.cell_card hc
  intro x hx q hq
  have hi := hq.intact hT hR hx hv hK
  obtain ⟨hΩ,hpr⟩ := hi.frame hB hν le_rfl
  exact ⟨⟨hR.1,hΩ,hi.nonneg,hi.upper,hpr.clean⟩,hm hi.upper hpr⟩

theorem Full.row_le (h : z.Full d) (hd : 0 < d) (hx : x ∈ z.ends) (hq : z.Fresh x q) (a : ↥Λ) :
    row G q a ((z.layer x).panel Λ) 1 ≤ ENNReal.ofReal (1/d) * row G q a (z.parentSet x) 1 := by
  rw [Marked.row_one G q a _ hq.1,Marked.row_one G q a _ hq.1,← ENNReal.ofReal_mul (by positivity)]
  have ht : Relative.points (z.parentSet x) ⊆ Relative.Probe.frame x.val z.s.v := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact (Layer.in_panel (p := z.layer x) (g := b)).mp (in_panel (z := z) (x := x) hb)
  have hs := (h.panel x hx q hq).2.total hd ht (h.cells x hx) a
  exact ENNReal.ofReal_le_ofReal hs

theorem Full.pass_le (h : z.Full d) (hd : 0 < d) (hx : x ∈ z.ends) (hq : z.Fresh x q)
    (e : z.Ticket x) (j : ℕ) :
    z.passRow j x e q ≤ ENNReal.ofReal (1/d) * z.startRow x e q := by
  rw [passRow,Layer.tested,startRow,mul_left_comm]
  refine le_trans ?_ (mul_le_mul_right (h.row_le hd hx hq e.val.2) _)
  rw [← lintegral_mul_const _ ?_]
  · refine lintegral_mono fun ω => mul_le_mul_right ?_ _
    rw [Layer.test_one]
    exact Finset.sum_le_sum fun _ _ => tsum_le_tsum fun _ =>
      mul_le_mul_left (Layer.flag_le ..) _
  exact measurable_weight fun _ _ => measurable_events ..

theorem Valid.coarse (hz : z.Valid) (h : z.Full d) (hd : 0 < d) (j : ℕ) :
    z.P j ≤ ENNReal.ofReal (1/d) * z.incomingMass := by
  rw [hz.incoming,← sum_scale (known_start z)]
  exact sum_le fun _ hx e _ hq => h.pass_le hd hx hq e j

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end

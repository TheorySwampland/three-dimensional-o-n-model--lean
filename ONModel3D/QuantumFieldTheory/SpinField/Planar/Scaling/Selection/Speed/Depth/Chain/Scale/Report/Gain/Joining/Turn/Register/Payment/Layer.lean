module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Payment.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Payment.Scaled

/-! Charge one layer at the original mesh allowance and pass the updated real denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Acceleration.Register (Geometry lattice)
open Translation.Packet (packets mem_packets grid capacity grid_capacity)
open Translation.Vacuum (edges hits distant)
open Shield.Frontier.Letter (Mesh Register Attached)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Partition (Region Objects Grouped payment value)
open scoped Classical

variable {m n L j : ℕ} {H r u δ B a K z ℓ : ℝ}
    {S P D V T : Objects} {M X : Region} {p q : Marked}
    {R : Register Site} {v : ℕ → ℝ}


open Precision (Layer)
open Real (exp)

variable {Q E F : Region → Type} [∀ X, Fintype (Q X)]
    [∀ X, NormedAddCommGroup (E X)] [∀ X, NormedSpace ℝ (E X)]
    [∀ X, NormedAddCommGroup (F X)] [∀ X, NormedSpace ℝ (F X)]
    {f : Objects → ℝ} {d : ∀ X, Q X → E X} {p₀ : Assembly F m H S}

omit [∀ X, NormedSpace ℝ (E X)] in
theorem payment_budget (hs : ∀ X ∈ S, Precision.Count.Connected H X)
    (m : ℕ) (hk : 0 ≤ K) (ha : Precision.Count.constant H * exp (2-a) ≤ 1/2)
    (hw : ∀ X ∈ S, payment d X * exp (a*(X.card-1:ℕ)) ≤ K) :
    Priced m S (payment d) (Translation.Packet.allowance m H*K) := by
  intro y
  refine (payment_bound hs m (w := payment d) (fun X => Precision.Partition.nonneg (d X)) y).trans ?_
  refine (sum_le_sum fun x _ => Precision.Count.weighted hs hk ha hw x).trans_eq ?_
  have he : (Block.tile 0 m y).card = (box m).card := card_map _
  rw [sum_const,nsmul_eq_mul,he,Translation.Packet.allowance,mul_assoc]

theorem Scaled.layer {A : ℝ} {b : ∀ v : Marked, ∀ T, Grouped Q E F v.1 T}
    (h : Scaled A m H S D P (R.current j) f d p₀ b)
    (g : Geometry m H r u δ) (hp : ∀ X ∈ P, Precision.Count.Connected H X)
    (hi : Includes m H S P) (hd : D ⊆ S) (he : Available m H S D (R.current j))
    (hj : j < n) (hL : capacity H ≤ L) (hb : 0 ≤ B) (hv : ∀ i, 0 ≤ v i)
    (hw : Priced m S (payment d) (v j)) (q : Marked → ℝ)
    (more : ∀ p ∈ attached m H S (R.current j), p.1 ∈ packets H D →
      Layer B L n v (j+1) (advanceRegister R j m p)
        (Precision.Partition.value H (outside m H P (R.current j) p) (z/A)
          (fun T => reading (b p T) d p₀)) (q p)) :
    Layer B L n v j R (Precision.Partition.value H D z f) (q empty) :=
  Draw.step g.positive.le hj hL hb hv (fun X => Precision.Partition.nonneg (d X)) hw
    (h.split g hp hi hd he) more

theorem Factors.layer {b : ∀ V T, Grouped Q E F V T}
    (h : Factors m H S D P (R.current j) f d p₀ b)
    (g : Geometry m H r u δ) (hp : ∀ X ∈ P, Precision.Count.Connected H X)
    (hi : Includes m H S P) (hd : D ⊆ S) (he : Available m H S D (R.current j))
    (hj : j < n) (hL : capacity H ≤ L) (hb : 0 ≤ B) (hv : ∀ i, 0 ≤ v i)
    (hw : Priced m S (payment d) (v j)) (q : Marked → ℝ)
    (more : ∀ p ∈ attached m H S (R.current j), p.1 ∈ packets H D →
      Layer B L n v (j+1) (advanceRegister R j m p)
        (Precision.Partition.value H (outside m H P (R.current j) p) z
          (fun T => reading (b p.1 T) d p₀)) (q p)) :
    Layer B L n v j R (Precision.Partition.value H D z f) (q empty) :=
  Draw.step g.positive.le hj hL hb hv (fun X => Precision.Partition.nonneg (d X)) hw
    (h.split g hp hi hd he) more

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end

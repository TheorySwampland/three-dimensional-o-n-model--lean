module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Lift.Reading

/-! Only the terminal letters whose daughter blocks meet the changed region contribute a likelihood factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Lift

open MeasureTheory Finset Reference Carrier Readout
open Critical Stress.Fixed
open Stress.Fixed.Construction.Mesh.Root.Block (width tile tile_disjoint)
open Recovery.Layer.Band.Tree (child child_mem combine one)
open Recovery.Letter (Word Sensor)
open Carrier.Spin (cellValue block)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {V W : Finset Site} {f g : (Site → A) → ℝ} {M ℓ ℓ' : ℕ}
    {P : Sensor A 0 ℓ} {Q : Sensor A 0 ℓ'} {ν : ProbabilityMeasure Ω}
    {p q : Letters A} {κ δ κ' δ' : ℝ} (T : Site → Word A M → Law A)

variable {B O : Finset Site}

/-- Two fine words can differ arbitrarily on the omitted region. -/
theorem compare (hf : Reads V f) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hT : ∀ i y a, κ ≤ (T i y).mass a)
    (hB : ∀ i ∈ V, i ∉ B → Disjoint (tile 0 M i) O)
    {w v : Site → A} (he : ∀ i ∉ O, w i = v i) :
    along T f w ≤ (κ⁻¹)^B.card * along T f v := by
  let k := fun i : ↥V => if i.val ∈ B then κ⁻¹ else 1
  have hprod : (∏ i, k i) ≤ (κ⁻¹)^B.card := by
    have hc : (univ.filter fun i : ↥V => i.val ∈ B).card ≤ B.card :=
      card_le_card_of_injOn Subtype.val (fun _ h => (mem_filter.mp h).2)
        Subtype.val_injective.injOn
    unfold k
    rw [← prod_filter,prod_const]
    exact pow_le_pow_right₀ ((one_le_inv₀ hk).mpr hk') hc
  let m := fun (w : Site → A) (y : ↥V → A) (i : ↥V) =>
    (T i.val (Spin.block M i.val w)).mass (y i)
  have hh (y : ↥V → A) (i : ↥V) : m w y i ≤ k i * m v y i := by
    unfold k
    split
    next h =>
      refine (le_inv_mul_iff₀ hk).mpr ?_
      exact (mul_le_of_le_one_right hk.le ((T _ _).le_one _)).trans (hT _ _ _)
    next h =>
      have hc : Spin.block M i.val w = Spin.block M i.val v :=
        funext fun d => he _ (fun hd => Finset.disjoint_left.mp
          (hB _ i.property h) (child_mem M i.val d) hd)
      unfold m
      rw [one_mul,hc]
  have hn (w : Site → A) (y : ↥V → A) (i : ↥V) : 0 ≤ m w y i := ((T _ _).positive _).le
  have hw (y : ↥V → A) : (∏ i, m w y i) ≤ (κ⁻¹)^B.card * ∏ i, m v y i := by
    refine (prod_le_prod₀ (fun i _ => hn w y i) (fun i _ => hh y i)).trans ?_
    rw [prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right hprod (prod_nonneg fun i _ => hn v y i)
  obtain ⟨g,hg,hpoly⟩ := polynomial hf
  unfold along
  rw [hpoly,hpoly,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw y) (hg y)

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end

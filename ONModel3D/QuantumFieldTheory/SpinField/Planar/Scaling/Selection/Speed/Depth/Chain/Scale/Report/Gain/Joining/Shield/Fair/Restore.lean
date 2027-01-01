module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
import Mathlib.Tactic.Ring
/-! Restore the full degree of the support before the physical quotient, also at a zero value of the parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair

open Finset
open scoped Classical

open Translation.Reversal (divide recover recurrence Regular marginal convolution pressure diagonal)

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    {t : ℂ} {a : Finset Site → ℂ}
    {X Y A B : Finset Site}

open Acceleration.Register (support lattice size mem_support apart_iff)
open Translation.Reversal (gas split_packet split_support support_split table normalizedPacket)
open Translation.Packet (Reading)

variable {D V P : Finset (Finset Site)} {H : ℝ}

open Acceleration.Register (Geometry)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (packets mem_packets labels remaining seedRegister outside)
open Translation.Vacuum (pieces distant)

variable {m : ℕ} {r u δ : ℝ} {Z M W : Finset Site} {T S : Finset (Finset Site)}


open Translation.Reversal (scalars)
open Translation.Packet (restore)

theorem gas_restore (hH : 0 ≤ H) (t : ℂ) (z : Reading) (X : Finset Site) :
    gas H (restore t z) X = t^X.card * gas H z X := by
  simp only [gas,scalars,restore,size,sum_singleton,prod_mul_distrib,prod_pow_eq_pow_sum]
  rw [show ∑ Y ∈ Translation.Reversal.split H X, Y.card = X.card by
    change size _ = _
    rw [← (split_packet hH X).support_card,support_split]]

theorem pressure_restore (hH : 0 ≤ H) (t : ℂ) (z : Reading) (X : Finset Site) :
    pressure 1 (gas H (restore t z)) X = pressure t (gas H z) X := by
  simp only [pressure,gas_restore hH,one_pow,one_mul]

theorem marginal_restore (hH : 0 ≤ H) (t : ℂ) (z : Reading) (X Y : Finset Site) :
    marginal 1 (gas H (restore t z)) X Y * t^Y.card = marginal t (gas H z) X Y * t^X.card := by
  simp only [marginal,gas_restore hH,one_pow,one_mul,sum_mul]
  refine sum_congr rfl fun V hV => ?_
  have hcard : X.card ≤ Y.card + V.card := (mem_filter.mp hV).2 ▸ card_union_le Y V
  rw [mul_right_comm,mul_right_comm _ (gas H z V) (t^X.card),← pow_add,← pow_add,
    Nat.sub_add_cancel hcard,add_comm V.card]

theorem divide_restore (hH : 0 ≤ H) (t : ℂ) (z : Reading) (X : Finset Site)
    {f k : Finset Site → ℂ} (α : ℂ) (he : ∀ Y ⊆ X, k Y = α * t^Y.card * f Y) :
    divide 1 (gas H (restore t z)) k X = α * t^X.card * divide t (gas H z) f X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    have hsum :
        (∑ Y ∈ X.ssubsets, marginal 1 (gas H (restore t z)) X Y *
          divide 1 (gas H (restore t z)) k Y) =
        α * t^X.card * ∑ Y ∈ X.ssubsets, marginal t (gas H z) X Y * divide t (gas H z) f Y := by
      rw [mul_sum]
      refine sum_congr rfl fun Y hY => ?_
      have hh := mem_ssubsets.mp hY
      rw [ih _ hh (fun _ h => he _ (h.trans hh.1))]
      have hm := marginal_restore hH t z X Y
      calc
        _ = α * (marginal 1 (gas H (restore t z)) X Y * t^Y.card) *
              divide t (gas H z) f Y := by ring
        _ = _ := by rw [hm]; ring
    rw [recurrence,recurrence t (gas H z) f,pressure_restore hH,he X Subset.rfl]
    simp only [smul_eq_mul,hsum]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end

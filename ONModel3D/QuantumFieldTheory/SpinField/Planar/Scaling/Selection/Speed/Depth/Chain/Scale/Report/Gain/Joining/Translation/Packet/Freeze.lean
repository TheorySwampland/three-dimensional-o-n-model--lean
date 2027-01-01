module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Layer

/-! Before the cutoff all selected packets survive. After it only the branch with no added packet is retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}

variable {D' : Finset (Finset Site)} {a e h : ℕ} {f g : Leaf} {B b c : ℝ}

open Attach (retained keep)
variable {w : Finset Site → ℂ} {q : Reading}

theorem kept (hH : 0 ≤ H) (hj : j ≤ ℓ/4) :
    retainedValue m hH S D M w q ℓ j =
      ∑ V ∈ branches m H S D M, (∏ X ∈ V, w X) * q V := by
  rw [retainedValue,retained,← attached_eq m hH,branches,sum_filter]
  refine sum_congr rfl fun V hv => ?_
  have hs := mem_powerset.mp (mem_filter.mp hv).1
  rw [saved,keep,ite_eq_left hj,ite_eq_left hs]
  split <;> simp

theorem frozen (hH : 0 ≤ H) (hj : ℓ/4 < j) :
    retainedValue m hH S D M w q ℓ j = q ∅ := by
  have he := (mem_active.mp (empty_active m H S D M 0)).1
  rw [retainedValue,retained,← attached_eq m hH,sum_eq_single_of_mem ∅ he,
    prod_empty,one_mul,saved,ite_eq_left (empty_subset _),ite_eq_left (mem_active.mp (empty_active m H S D M 0)).2.1]
  intro V _ hn
  rw [saved,keep,ite_eq_right (not_le.mpr hj),ite_eq_right (fun h => hn (subset_empty.mp h)),
    mul_zero]

def scale (w : Finset Site → ℂ) (V : Finset (Finset Site)) :=
  ∏ X ∈ V, w X

def weight (w : Finset Site → ℂ) (t : ℂ) (X : Finset Site) := w X * t ^ X.card

theorem weight_prod (w : Finset Site → ℂ) (t : ℂ) (V : Finset (Finset Site)) :
    (∏ X ∈ V, weight w t X) = scale w V * t ^ size V := by
  simp only [weight,scale,size,prod_mul_distrib,prod_pow_eq_pow_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end

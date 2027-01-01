module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Response

/-! Variation of the dual matrix on every template pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ

variable {κ J : Type} [MeasurableSpace κ] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    {N : Tuning κ} (A : Motor F N r o)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (ha : Room.Ample F N F.bound) (hf : Fit F)

variable [Fintype κ] [DiscreteMeasurableSpace κ]

local notation "R₀" => Separated.Quotient D M
local notation "A₀" => result D M π T u x
local notation "K₀" => read o u x D M A.link'
local notation "Pairs" => Fin F.ends.count × Fin F.ends.count

include hx h₀

theorem pairing (q : Pairs) (ha : Room.Ample F N F.bound) :
    A₀ A.pairingRow q = A₀ A.answer (Motor.facing F N q) := by
  rw [← one_smul ℝ (A₀ A.answer _)]
  refine result_scale D M π T hx h₀ _ _ _ _ _ ?_
  intro i W
  exact paid W _ _ _ _ _ (ha.facing_price A q i)

theorem link_entry (q : Pairs) (i : Fin r) :
    π (read o u x D M A.linkRow (q,i)) =
      ∑ p : Pairs, π (K₀ (p.1,q.2)) * π (K₀ (q.1,p.2)) *
        π (read o u x D M A.pairingRow (p,i)) := by
  erw [Motor.linkRow,summed D M π hx h₀]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hv := analytic o u hx h₀ A.link' (p.1,q.2)
  have hw := analytic o u hx h₀ A.link' (q.1,p.2)
  have hp := analytic o u hx h₀ A.pairingRow (p,i)
  change π (sample D M (fun z => scalar o u x A.link' (p.1,q.2) z *
    scalar o u x A.link' (q.1,p.2) z * scalar o u x A.pairingRow (p,i) z)) = _
  erw [sample_mul D M (hv.mul hw) hp,sample_mul D M hv hw,map_mul,map_mul]
  rfl

theorem link_row (q : Pairs) (ha : Room.Ample F N F.bound) :
    A₀ A.linkRow q = ∑ p : Pairs, π (K₀ (p.1,q.2)) * π (K₀ (q.1,p.2)) *
      A₀ A.answer (Motor.facing F N p) := by
  simp only [← pairing D M π T A hx h₀ _ ha]
  simp only [result,row,link_entry D M π A hx h₀,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end

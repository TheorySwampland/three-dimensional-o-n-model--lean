module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Act

/-! Keep the color fixed while taking the direction row in the solved column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

variable {I P : Type} [Fintype I] [MeasurableSpace P]

def pick (u : Wide) (x : (Fin r → ℝ) → Table.Map F.Tone)
    (S : F.Quantity o P) (a : Fin r → P) :=
  row π T (fun i => read o u x D M S (a i))

include hx h₀ in
theorem pick_sum (S : I → F.Quantity o P) (c : Weight P) (hc : ∀ i, (S i).weight = c)
    (a : Fin r → P) : pick D M π T u x (Symbol.sum S c hc) a =
      ∑ i, pick D M π T u x (S i) a := by
  simp only [pick,row,summed D M π hx h₀ S c hc,Finset.sum_mul]
  exact Finset.sum_comm

include hx h₀ in
theorem pick_act {B A : Type} [MeasurableSpace B] [MeasurableSpace A] [MeasurableSpace I]
    [DiscreteMeasurableSpace B] [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace I]
    [Countable A] [Countable B]
    (G : F.Quantity o (A × I)) (hg : G.weight = Weight.one)
    (X : F.Quantity o (I × B)) (hx' : X.weight = Weight.one) (a : A) (b : Fin r → B) :
    pick D M π T u x (F.act G hg X hx') (fun j => (a,b j)) =
      ∑ i, π (read o u x D M G (a,i)) * pick D M π T u x X (fun j => (i,b j)) := by
  erw [Frame.act,pick_sum D M π T hx h₀]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pick,pick,row,row,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hh := sample_mul D M (analytic o u hx h₀ G (a,i)) (analytic o u hx h₀ X (i,b j))
  rw [← mul_assoc,← map_mul π]
  exact congrArg (fun v => π v * T j) hh

include hx h₀ in
theorem pick_charge [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Fintype κ]
    {B : Type} [MeasurableSpace B] [DiscreteMeasurableSpace B] [Countable B]
    (X : F.Quantity o (κ × B)) (hx' : X.weight = Weight.one) (a : Fin F.ends.count)
    (b : Fin r → B) :
    pick D M π T u x (F.charge X hx') (fun j => (a,b j)) =
      ∑ i, F.ends.right i a • pick D M π T u x X (fun j => (i,b j)) := by
  erw [Frame.charge,pick_sum D M π T hx h₀]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pick,pick,row,row,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [constant D M π _ _ (analytic o u hx h₀ X (i,b j)) (F.ends.right i a)
    (fun z => mul_comm _ _),smul_mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end

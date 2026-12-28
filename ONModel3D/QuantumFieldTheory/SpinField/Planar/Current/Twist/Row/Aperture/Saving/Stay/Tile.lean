module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Penalty

/-! A ball about a mark contains the entire grid cell of that mark.
The two end intervals of its clock can be paid on the smaller cell
before summing over the marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay

open NonGaussian Threshold Bridge Bridge.Chain Scaling.Record
open IntegerCharge.Growth.History (State)
open scoped ENNReal Classical

variable {N j d : ℕ} {ν : State} {V : Contact.Annulus} {τ C : ℝ}

def near (x : Cell N) (R : ℝ) := Finset.univ.filter fun i : Cell N => dist i.val x.val ≤ R

def short (R m : ℝ) (x : Cell N) (U : Cell N × Cell N) :=
  cost (Chosen.graph N) x U (edge (near x R) (4*m) (Z (Chosen.graph N)))

theorem tile (hs : Cover.ShortAt ν V N j d C) (hτ : 0 < τ) :
    (∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val ∈ Contact.region V j),
      ENNReal.ofReal (Contact.unit ν j) * ∑ U ∈ ends V N j x.val,
        short (2 * (2:ℝ)^(j-d)) (τ * Contact.clock ν j) x U) ≤
      ENNReal.ofReal (8*C*τ * Contact.clock ν j) := by
  rw [show 8*C*τ = C*(8*τ) by ring]
  apply hs _ _ (by positivity)
  intro z U
  let Y := Finset.univ.filter fun x : Cell N => x.val-z ∈ box (2^(j-d))
  let M := 4 * (τ * Contact.clock ν j)
  have hy (x : Cell N) (hx : x ∈ Y) : dist x.val z ≤ 2^(j-d) := by
    rw [dist_eq_norm]
    simpa only [Nat.cast_pow,Nat.cast_two] using
      Critical.mem_box_norm.mp (Finset.mem_filter.mp hx).2
  have hb (x : Cell N) (hx : x ∈ Y) : Y ⊆ near x (2 * (2:ℝ)^(j-d)) := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i,?_⟩
    rw [two_mul]
    exact (dist_triangle_right ..).trans (add_le_add (hy i hi) (hy x hx))
  refine le_trans ?_ ((edge_sum (Chosen.graph N) Y U M).trans_eq ?_)
  · exact Finset.sum_le_sum fun x hx => cost_mono _ _ _ fun _ _ hq _ _ ht =>
      edge_subset _ (hb x hx) hq ht
  rw [show 2*M = 8*τ * Contact.clock ν j by unfold M; ring]
  simp only [Y,Finset.mem_filter,Finset.mem_univ,true_and]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay
end

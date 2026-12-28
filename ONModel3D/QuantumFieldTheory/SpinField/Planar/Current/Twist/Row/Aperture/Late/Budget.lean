module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Split

/-! Apply the one-sided square inequality separately on each cell. The
ordinary term is charged only to a true hit with separated endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open Chosen (graph ends mark Law)
open scoped ENNReal Classical

open Contact (region window grid)
variable {V : Annulus} {N i j : ℕ}

def incident (V : Annulus) (N i j : ℕ) :=
  ∑ e ∈ window j, ∑ z ∈ grid (V.C+2) i j, touches N e (cell V i j e z)

theorem one_price (d : ℝ≥0∞) (r H : ℝ) (hi : i ≤ j) (hN : (V.C+2)*2^j ≤ N) :
    d * oneWay V N j r H ≤ 2 * (d^2 * incident V N i j + 2 * pairs N V i j r H) := by
  have hs (e : Site × Site) (z : Site) : cell V i j e z ⊆ box N :=
    fun _ hx => Chosen.box_in hN (cell_site hx)
  unfold oneWay
  simp only [← cell_sum hi V]
  simp only [incident,pairs,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun z _ => ?_
  simpa only [Finset.mul_sum] using price d r H N e _ (hs e z)

theorem incident_le (hi : i ≤ j) (hs : (2:ℝ)^i ≤ V.a/4 * 2^j) (N : ℕ) :
    incident V N i j ≤ ∑ z ∈ grid (V.C+2) i j,
      ∑ e ∈ Scaling.Thermal.Length.ends (V.a/4) (V.A+V.a) j z, Cover.hit N i z e := by
  rw [incident,Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  have h : Scaling.Thermal.Length.ends (V.a/4) (V.A+V.a) j z ⊆ window j := Finset.filter_subset ..
  rw [← Finset.sum_subset h (f := fun e => touches N e (cell V i j e z))]
  · refine Finset.sum_le_sum fun e _ => tsum_le_tsum fun w => ?_
    split
    · rename_i hw
      obtain ⟨p,hp,ha⟩ := hw
      rw [ite_eq_left (show ∃ a ∈ w, a.val-z ∈ box (2^i) from ⟨p,hp,cell_box hi ha⟩)]
    exact zero_le
  intro e _ he
  have hz : cell V i j e z = ∅ := Finset.eq_empty_of_forall_notMem fun _ hx =>
    he (cell_end hi hs hx)
  simp [touches,hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Hit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Grid

/-! Cover each mark by the original grid. The ordinary path weight
is evaluated at the actual temperature of that row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty

open NonGaussian Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Record.Contact (Annulus region grid grid_card clock unit)
open Thermal.Length (ends)
open Current.Twist.Row.Aperture
open Current.Twist.Row.Aperture.Saving (Cell)
open scoped ENNReal Classical

variable {N i j : ℕ} {z : Site} (b : Length.Band)
local notation "ν" => XY.freeState b

theorem cube_sum (V : Annulus) (h : (2:ℝ)^i ≤ V.a/4 * 2^j)
    (E : Cell N → Cell N × Cell N → ℝ≥0∞) (m : ℝ≥0∞)
    (he : ∀ U : Cell N × Cell N, (∑ x ∈ Finset.univ.filter
      (fun x : Cell N => x.val-z ∈ box (2^i)), E x U) ≤
      m * ∑' w : List (Cell N), if ∃ a ∈ w, a.val-z ∈ box (2^i)
        then Bridge.ordinary (Clock.graph b N) 1 U.1 U.2 w else 0) :
    (∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val-z ∈ box (2^i)),
      ∑ U ∈ Current.Twist.Row.Aperture.Saving.ends V N j x.val, E x U) ≤
      m * ∑ e ∈ ends (V.a/4) (V.A+V.a) j z, Delay.hit b N i z e := by
  let F := ends (V.a/4) (V.A+V.a) j z
  let G := Finset.univ.filter fun U : Cell N × Cell N => (U.1.val,U.2.val) ∈ F
  let S := Finset.univ.filter fun x : Cell N => x.val-z ∈ box (2^i)
  have hs (x : Cell N) (hx : x ∈ S) : Current.Twist.Row.Aperture.Saving.ends V N j x.val ⊆ G := by
    intro U hu
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hu
    obtain ⟨ha',ha''⟩ := Cover.rim_move h (Finset.mem_filter.mp hx).2 ha
    obtain ⟨hb',hb''⟩ := Cover.rim_move h (Finset.mem_filter.mp hx).2 hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha',hb'⟩,ha'',hb''⟩⟩
  calc
    _ ≤ ∑ x ∈ S, ∑ U ∈ G, E x U := Finset.sum_le_sum fun x hx =>
      Finset.sum_le_sum_of_subset_of_nonneg (hs x hx) fun _ _ _ => zero_le
    _ ≤ ∑ U ∈ G, m * Delay.hit b N i z (U.1.val,U.2.val) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun U _ => by rw [Delay.hit_eq]; exact he U
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_right
      refine Finset.sum_le_sum_of_injOn (fun U : Cell N × Cell N => (U.1.val,U.2.val))
        (fun _ _ _ _ hh => Prod.ext (Subtype.ext (congrArg Prod.fst hh))
          (Subtype.ext (congrArg Prod.snd hh))) ?_ (fun _ _ => le_rfl) (fun _ _ _ => zero_le)
      intro e he
      obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp hU).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty

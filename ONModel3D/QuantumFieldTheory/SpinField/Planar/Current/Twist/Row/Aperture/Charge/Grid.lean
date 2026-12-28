module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Hit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reading

/-! Cover a marked site by a grid cube. Endpoints separated from
the mark remain separated from its center. This allows one fixed
endpoint sum for the whole cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover

open NonGaussian Bridge
open NonGaussian.Threshold (betaChi_pos)
open Scaling.Record.Contact (Annulus region grid grid_cover)
open Scaling.Thermal.Length (ends)
open Saving (Cell)
open scoped ENNReal Classical

variable {V : Annulus} {N i j : ℕ} {z : Site}

theorem grid_sum (V : Annulus) (hij : i ≤ j) (f : Cell N → ℝ≥0∞) :
    (∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val ∈ region V j), f x) ≤
    ∑ z ∈ grid (V.C+2) i j, ∑ x ∈ Finset.univ.filter
      (fun x : Cell N => x.val-z ∈ box (2^i)), f x := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  split
  · rename_i hx
    obtain ⟨z,hz,he⟩ := grid_cover (C := V.C+2) hij hx
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun z => if x.val-z ∈ box (2^i) then f x else 0) (fun _ _ => zero_le) hz)
    exact (ite_eq_left he).symm.le
  exact zero_le

private theorem rim_move (h : (2:ℝ)^i ≤ V.a/4 * 2^j)
    {x : Cell N} (hx : x.val-z ∈ box (2^i)) {a : Cell N} (ha : a ∈ Saving.rim V N j x.val) :
    a.val ∈ box (2^j) ∧ ‖a.val-z‖ ∈ Set.Icc (V.a/4 * 2^j) ((V.A+V.a)*2^j) := by
  obtain ⟨_,hu,hl,hr⟩ := Finset.mem_filter.mp ha
  have hd := Critical.mem_box_norm.mp hx
  rw [Nat.cast_pow,Nat.cast_two] at hd
  have h₁ := dist_triangle a.val z x.val
  have h₂ := dist_triangle a.val x.val z
  rw [dist_comm z x.val] at h₁
  simp only [dist_eq_norm] at h₁ h₂
  exact ⟨hu,by linarith only [h,hd,h₁,hl],
    by linarith only [h,hd,h₂,hr,show (0:ℝ) ≤ 2^i by positivity]⟩

theorem cube_sum (V : Annulus) (h : (2:ℝ)^i ≤ V.a/4 * 2^j)
    (E : Cell N → Cell N × Cell N → ℝ≥0∞) (m : ℝ≥0∞)
    (he : ∀ U : Cell N × Cell N, (∑ x ∈ Finset.univ.filter
      (fun x : Cell N => x.val-z ∈ box (2^i)), E x U) ≤
      m * ∑' w : List (Cell N), if ∃ a ∈ w, a.val-z ∈ box (2^i)
        then ordinary (freeGraph betaChi_pos.le (box N)) 1 U.1 U.2 w else 0) :
    (∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val-z ∈ box (2^i)),
      ∑ U ∈ Saving.ends V N j x.val, E x U) ≤
      m * ∑ e ∈ ends (V.a/4) (V.A+V.a) j z, hit N i z e := by
  let F := ends (V.a/4) (V.A+V.a) j z
  let G := Finset.univ.filter fun U : Cell N × Cell N => (U.1.val,U.2.val) ∈ F
  let S := Finset.univ.filter fun x : Cell N => x.val-z ∈ box (2^i)
  have hs (x : Cell N) (hx : x ∈ S) : Saving.ends V N j x.val ⊆ G := by
    intro U hu
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hu
    obtain ⟨ha',ha''⟩ := rim_move h (Finset.mem_filter.mp hx).2 ha
    obtain ⟨hb',hb''⟩ := rim_move h (Finset.mem_filter.mp hx).2 hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha',hb'⟩,ha'',hb''⟩⟩
  calc
    _ ≤ ∑ x ∈ S, ∑ U ∈ G, E x U := Finset.sum_le_sum fun x hx =>
      Finset.sum_le_sum_of_subset_of_nonneg (hs x hx) fun _ _ _ => zero_le
    _ ≤ ∑ U ∈ G, m * hit N i z (U.1.val,U.2.val) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun U _ => by rw [hit_eq]; exact he U
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_right
      refine Finset.sum_le_sum_of_injOn (fun U : Cell N × Cell N => (U.1.val,U.2.val))
        (fun _ _ _ _ hh => Prod.ext (Subtype.ext (congrArg Prod.fst hh))
          (Subtype.ext (congrArg Prod.snd hh))) ?_ (fun _ _ => le_rfl) (fun _ _ _ => zero_le)
      intro e he
      obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp hU).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover

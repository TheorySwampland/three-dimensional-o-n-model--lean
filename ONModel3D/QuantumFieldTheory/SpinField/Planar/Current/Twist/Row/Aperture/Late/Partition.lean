module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Pair

/-! Choose one grid center per eligible site. Once the marks are summed
over the cells, each ordered pair occurs at most once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open Chosen (graph ends mark Law)
open scoped ENNReal Classical

open Contact (region grid)
variable {V : Annulus} {i j N : ℕ} {x y z : Site} {e : Site × Site}

def near (V : Annulus) (j : ℕ) (x : Site) :=
  Scaling.Thermal.Length.ends (V.a/2) (V.A+V.a/2) j x

def allowed (V : Annulus) (j : ℕ) (e : Site × Site) :=
  (region V j).filter fun x => e ∈ near V j x

def label (V : Annulus) (i j : ℕ) (x : Site) : Site :=
  if h : ∃ z ∈ grid (V.C+2) i j, x-z ∈ box (2^i) then h.choose else 0

def cell (V : Annulus) (i j : ℕ) (e : Site × Site) (z : Site) :=
  (allowed V j e).filter fun x => label V i j x = z

theorem label_spec (hi : i ≤ j) (hx : x ∈ region V j) :
    label V i j x ∈ grid (V.C+2) i j ∧ x-label V i j x ∈ box (2^i) := by
  have h := Contact.grid_cover (C := V.C+2) hi hx
  rw [label,dite_eq_left h]
  exact h.choose_spec

theorem cell_site (hx : x ∈ cell V i j e z) : x ∈ region V j :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1

theorem cell_near (hx : x ∈ cell V i j e z) : e ∈ near V j x :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2

theorem cell_box (hi : i ≤ j) (hx : x ∈ cell V i j e z) : x-z ∈ box (2^i) := by
  rw [← (Finset.mem_filter.mp hx).2]
  exact (label_spec hi (cell_site hx)).2

theorem cell_dist (hi : i ≤ j) (hx : x ∈ cell V i j e z) : dist x z ≤ 2^i := by
  rw [dist_eq_norm]
  exact_mod_cast Critical.mem_box_norm.mp (cell_box hi hx)

theorem cell_good (hi : i ≤ j) (hx : x ∈ cell V i j e z) (hy : y ∈ cell V i j e z) :
    Excursion.Good V j (2*2^i) x y e := by
  have h (p : Site) (hp : p ∈ cell V i j e z) :
      V.a/3*2^j ≤ dist e.1 p ∧ V.a/3*2^j ≤ dist e.2 p := by
    have ha := pos_of_mul_pos_left (zero_lt_one.trans_le V.room) (by positivity)
    have hb : V.a/3*2^j ≤ V.a/2*2^j :=
      mul_le_mul_of_nonneg_right (by linarith only [ha]) (by positivity)
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp (cell_near hp)
    rw [dist_eq_norm,dist_eq_norm]
    exact ⟨hb.trans h₁.1,hb.trans h₂.1⟩
  refine ⟨?_,(h _ hx).1,(h _ hx).2,h _ hy⟩
  linarith only [dist_triangle_right x y z,cell_dist hi hx,cell_dist hi hy]

theorem cell_end (hi : i ≤ j) (hs : (2:ℝ)^i ≤ V.a/4 * 2^j)
    (hx : x ∈ cell V i j e z) :
    e ∈ Scaling.Thermal.Length.ends (V.a/4) (V.A+V.a) j z := by
  have h (p : Site) (hp : ‖p-x‖ ∈ Set.Icc (V.a/2*2^j) ((V.A+V.a/2)*2^j)) :
      ‖p-z‖ ∈ Set.Icc (V.a/4*2^j) ((V.A+V.a)*2^j) := by
    have h₁ := dist_triangle_right p x z
    have h₂ := dist_triangle p x z
    have h₃ := cell_dist hi hx
    simp only [dist_eq_norm] at h₁ h₂ h₃
    exact ⟨by linarith only [hp.1,h₁,h₃,hs],by linarith only [hp.2,h₂,h₃,hs,show (0:ℝ) ≤ 2^i by positivity]⟩
  obtain ⟨he,ha,hb⟩ := Finset.mem_filter.mp (cell_near hx)
  exact Finset.mem_filter.mpr ⟨he,h _ ha,h _ hb⟩

theorem cell_sum (hi : i ≤ j) (V : Annulus) (e : Site × Site) (f : Site → ℝ≥0∞) :
    (∑ z ∈ grid (V.C+2) i j, ∑ x ∈ cell V i j e z, f x) =
      ∑ x ∈ allowed V j e, f x :=
  Finset.sum_fiberwise_of_maps_to (g := label V i j)
    (fun _ hx => (label_spec hi (Finset.mem_filter.mp hx).1).1) _

theorem cell_pair (hi : i ≤ j) (V : Annulus) (e : Site × Site) (f : Site → Site → ℝ≥0∞) :
    (∑ z ∈ grid (V.C+2) i j, ∑ x ∈ cell V i j e z, ∑ y ∈ cell V i j e z, f x y) ≤
      ∑ x ∈ region V j, ∑ y ∈ region V j, f x y := by
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := allowed V j e)
    (Finset.filter_subset ..) fun _ _ _ => zero_le)
  rw [← cell_sum hi V e]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (fun _ h => cell_site h) fun _ _ _ => zero_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

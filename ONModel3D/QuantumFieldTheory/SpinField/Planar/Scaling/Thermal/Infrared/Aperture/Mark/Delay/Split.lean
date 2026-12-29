module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Front

/-! The earlier near visit belongs to the first prefix or an
excursion separates two marks. Keep both tests on the same row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (Annulus)
open scoped ENNReal Classical

variable (τ : Length.Band)
local notation "ν" => XY.freeState τ


open Current.Twist.Row.Aperture.Late (ordered_cut atom atom_joint Past cell cell_pair cell_site cell_good)
open Current.Twist.Row.Aperture.Late renaming history → earlier

variable {N i j l : ℕ} {V : Annulus} {x y z : Site} {e : Site × Site} {t r H : ℝ}

def route (V : Annulus) (N j : ℕ) (t H : ℝ) (x y : Site) (e : Site × Site) :=
  ∑' v, ∑' u, ∑' w, Excursion.entry τ V N j t H x y e v u w

theorem twice_le (hy : y ∈ Contact.region V j) (hr : r ≤ 2^l)
    (hg : Current.Twist.Row.Aperture.Excursion.Good V j t x y e) :
    twice τ N r H e x y ≤ front τ V l j N x y e + route τ V N j t H x y e := by
  unfold twice
  split
  · rename_i h
    let a : ↥(box N) := ⟨e.1,h.2.2.1⟩
    let b : ↥(box N) := ⟨e.2,h.2.2.2⟩
    let X : ↥(box N) := ⟨x,h.1⟩
    let Y : ↥(box N) := ⟨y,h.2.1⟩
    refine le_trans ?_ (add_le_add (front_sum τ (i := l) a X Y b hy) le_rfl)
    unfold route
    simp only [← tsum_add]
    refine ordered_cut X Y (earlier y r H) (fun w => atom (Clock.graph τ N) a b w [X,Y]) _
      (fun v u w he hp => ?_)
    rw [atom_joint (Clock.graph τ N) a b v u w he]
    rw [List.dropLast_append_of_ne_nil (by simp : X::u ≠ [])] at hp
    rcases Past.split hp with ⟨p,hp,hd⟩|⟨p,hp,hd⟩
    · have hh : ∃ z ∈ v ++ [X], z.val - Y.val ∈ box (2^l) := by
        refine ⟨p,List.mem_append_left _ hp,Critical.mem_box_norm.mpr ?_⟩
        rw [dist_eq_norm] at hd
        exact_mod_cast hd.trans hr
      rw [ite_eq_left hh]
      exact le_add_right le_rfl
    · have hh : Current.Twist.Row.Aperture.Excursion.Good V j t x y e ∧ (∃ z ∈ X::u, H ≤ dist z.val y) :=
        ⟨hg,p,List.mem_of_mem_dropLast hp,hd⟩
      rw [Excursion.entry,dite_eq_left h,ite_eq_left hh]
      exact le_add_left le_rfl
  exact zero_le

def pairs (N : ℕ) (V : Annulus) (i j : ℕ) (r H : ℝ) :=
  ∑ e ∈ Contact.window j, ∑ z ∈ Contact.grid (V.C+2) i j,
    ∑ x ∈ cell V i j e z, ∑ y ∈ cell V i j e z, twice τ N r H e x y

theorem pair_split (N : ℕ) (V : Annulus) (hi : i ≤ j) (hr : r ≤ 2^l) (H : ℝ) :
    ENNReal.ofReal (Contact.unit ν j) * pairs τ N V i j r H ≤
      ENNReal.ofReal (Contact.unit ν j) * prior τ V l j N +
        Excursion.mass τ V N j (2*2^i) H := by
  have hu (e : Site × Site) :
      (∑ z ∈ Contact.grid (V.C+2) i j, ∑ x ∈ cell V i j e z, ∑ y ∈ cell V i j e z,
        twice τ N r H e x y) ≤
      ∑ x ∈ Contact.region V j, ∑ y ∈ Contact.region V j,
        (front τ V l j N x y e + route τ V N j (2*2^i) H x y e) := by
    refine le_trans ?_ (cell_pair hi V e _)
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ hx =>
      Finset.sum_le_sum fun _ hy => twice_le τ (cell_site hy) hr (cell_good hi hx hy)
  refine (mul_le_mul_right (Finset.sum_le_sum fun e _ => hu e) _).trans_eq ?_
  rw [Finset.sum_comm]
  simp only [prior,route,Excursion.mass,Finset.mul_sum,mul_add,Finset.sum_add_distrib,
    ENNReal.tsum_mul_left]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay
end

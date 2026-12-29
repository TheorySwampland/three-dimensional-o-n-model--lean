module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Scale

/-! Read both groups from the same charged lattice table.
The neutral comparison needs balance only in the exterior word.
The multipliers of an inner leg are independent of its sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical

open Critical Critical.Interaction Collision NonGaussian Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fusion.Charge (reading)
open Stress.Fusion.Odd (shrink StationaryTerm)
open scoped RealInnerProductSpace Topology Classical

variable {ν : Collision.State} {K : Kernel 2} {Δ : ℝ}
    {A B P N : List (Point 2)} {m n : ℕ}

namespace Sample

variable (h : Sample ν K) {t : ℝ}

def raw (k : ℕ) : Collision.Stable.Data (Point 2) :=
  fun A B => (h.entry k A B : ℂ)

theorem raw_result (k : ℕ) : Collision.Stable.Result (h.raw k) :=
  (Cloud.site_result h.free (fun _ => h.unit k) 0).pullPair (h.site k) (h.site k)

theorem raw_bound (k : ℕ) (A B P N : List (Point 2)) (he : P.length = N.length) :
    Collision.Group.Word.Bound (h.raw k) A B P N := by
  have hf : h.raw k = Collision.Stable.scaled
      (fun p n => siteMoment ν (p.map (h.site k)) (n.map (h.site k)))
      (fun _ => (h.unit k).val) (fun _ => (h.unit k).val) := by
    funext p n
    simp only [raw,entry,Cloud.site,List.length_map,Collision.Stable.scaled,
      List.map_const',List.prod_replicate,pow_add,Ring.spinUnit,Complex.ofReal_mul]
    exact congrArg (_ * ·) (siteMoment_real h.free _ _).symm
  rw [hf]
  exact (Collision.Group.Word.Bound.pull (h.site k)
    (Collision.Group.Word.site h.free _ _ _ _ (by simpa only [List.length_map] using he))).scale
    _ (fun _ => (h.unit k).property.le)

abbrev Slot := Point 2 ⊕ Point 2

def place (t : ℝ) : Slot → Point 2 := Sum.elim (t • ·) id

def weight (Δ t : ℝ) : Slot → ℝ := Sum.elim (fun _ => t^Δ) (fun _ => 1)

theorem weight_nonneg (Δ : ℝ) (ht : 0 < t) : 0 ≤ weight Δ t := by
  rintro (i|i)
  · exact (Real.rpow_pos_of_pos ht _).le
  exact zero_le_one

def table (Δ t : ℝ) (k : ℕ) : Collision.Stable.Data Slot :=
  Collision.Stable.scaled (fun p n => h.raw k (p.map (place t)) (n.map (place t)))
    (weight Δ t) (weight Δ t)

theorem result (Δ : ℝ) (ht : 0 < t) (k : ℕ) :
    Collision.Stable.Result (h.table Δ t k) :=
  ((h.raw_result k).pullPair (place t) (place t)).scale _ _
    (weight_nonneg Δ ht) (weight_nonneg Δ ht)

theorem bound (Δ : ℝ) (ht : 0 < t) (k : ℕ) (p n a b : List Slot) (he : a.length = b.length) :
    Collision.Group.Word.Bound (h.table Δ t k) p n a b :=
  (Collision.Group.Word.Bound.pull (place t) (h.raw_bound k _ _ _ _
    (by simpa only [List.length_map] using he))).scale _ (weight_nonneg Δ ht)

def combine (A P : List (Point 2)) : List Slot := A.map Sum.inl ++ P.map Sum.inr

theorem joint (Δ t : ℝ) (k : ℕ) (A B P N : List (Point 2)) :
    (h.table Δ t k (combine A P) (combine B N)).re =
      (t^Δ) ^ (A.length+B.length) * h.entry k (shrink t A ++ P) (shrink t B ++ N) := by
  simp only [table,combine,Collision.Stable.scaled,raw,List.map_append,List.map_map,
    Function.comp_def,weight,place,Sum.elim_inl,Sum.elim_inr,List.map_id,
    List.prod_append,List.map_const',List.prod_replicate,one_pow,mul_one,
    Complex.re_ofReal_mul,Complex.ofReal_re,pow_add,shrink]

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position.Count
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Frame

/-! The fourteenth root of the inverse radius absorbs the two
high moments. Its thirteenth power is summable at the exterior
of every axis-aligned rectangle, even for intersecting records. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open StatisticalMechanics
open Finset
open StatisticalMechanics.PhaseDiagram.Decay.Radial (rad abs_le_rad)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position (weight_nonneg)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)

variable {r : ℕ} {S : Finset Site} {x : Site}

def distances (r : ℕ) (S : Finset Site) (x : Site) :=
  insert r (S.image fun y => rad (x-y))

def radius (r : ℕ) (S : Finset Site) (x : Site) : ℕ :=
  (distances r S x).min' ⟨r,mem_insert_self ..⟩

theorem radius_le (r : ℕ) (S : Finset Site) (x : Site) : radius r S x ≤ r :=
  min'_le _ _ (mem_insert_self ..)

theorem radius_dist (r : ℕ) (x : Site) {y : Site} (hy : y ∈ S) :
    radius r S x ≤ rad (x-y) :=
  min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ hy))

/-- At already known spins the cost is set to one. -/
def ratio (r : ℕ) (S : Finset Site) (x : Site) : ℝ :=
  if x ∈ S then 1 else (r : ℝ) / max 1 (radius r S x : ℝ)

def root (r : ℕ) (S : Finset Site) (x : Site) : ℝ :=
  ratio r S x ^ ((14 : ℝ)⁻¹)

theorem ratio_one (hr : 1 ≤ r) (S : Finset Site) (x : Site) : 1 ≤ ratio r S x := by
  rw [ratio]
  split
  · exact le_rfl
  exact (one_le_div (by positivity)).mpr (max_le (by exact_mod_cast hr)
    (by exact_mod_cast radius_le r S x))

theorem root_one (hr : 1 ≤ r) (S : Finset Site) (x : Site) : 1 ≤ root r S x :=
  Real.one_le_rpow (ratio_one hr S x) (by positivity)

theorem root_power (hr : 1 ≤ r) (S : Finset Site) (x : Site) :
    root r S x ^ 14 = ratio r S x := by
  simpa only [Nat.cast_ofNat,root] using
    Real.rpow_inv_natCast_pow (zero_le_one.trans (ratio_one hr S x)) (by decide : (14:ℕ) ≠ 0)

theorem root_face (hr : 1 ≤ r) (S : Finset Site) (x : Site) :
    root r S x ^ 13 = ratio r S x ^ (13/14 : ℝ) := by
  rw [root,← Real.rpow_mul_natCast (zero_le_one.trans (ratio_one hr S x))]
  norm_num

def face (r : ℕ) (x : Site) (i : Fin 3) (z : ℤ) : ℝ :=
  StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position.weight (13/14) r ((x i : ℝ) + -(z : ℝ))

def wall (r : ℕ) (x : Site) (e : Site × Site) : ℝ :=
  ∑ i : Fin 3, (face r x i (e.1 i) + face r x i (e.2 i))

theorem face_nonneg (hr : 1 ≤ r) (x : Site) (i : Fin 3) (z : ℤ) :
    0 ≤ face r x i z := weight_nonneg (by exact_mod_cast hr)

theorem wall_nonneg (hr : 1 ≤ r) (x : Site) (e : Site × Site) :
    0 ≤ wall r x e :=
  sum_nonneg fun _ _ => add_nonneg (face_nonneg hr ..) (face_nonneg hr ..)

theorem face_le (hr : 1 ≤ r) (hx : x ∉ S) {i : Fin 3} {z : ℤ}
    (hn : |(x i:ℝ) - z| ≤ radius r S x) :
    root r S x ^ 13 ≤ face r x i z := by
  have hu : |(x i:ℝ) - z| ≤ (r:ℝ) := hn.trans (Nat.cast_le.mpr (radius_le r S x))
  rw [root_face hr,ratio,ite_eq_right hx,face,
    StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position.weight,← sub_eq_add_neg,ite_eq_left hu]
  exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left
    (Nat.cast_nonneg _) (by positivity) (max_le_max le_rfl hn)) (by norm_num)

theorem wall_le (hr : 1 ≤ r) (hx : x ∉ S) {e : Site × Site} (hx' : x ∉ rect e)
    {y : Site} (hy : y ∈ rect e) (h : rad (x-y) = radius r S x) :
    root r S x ^ 13 ≤ wall r x e := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt mem_rect.mpr hx')
  have hd := abs_le_rad (x-y) i
  rw [h,Pi.sub_apply,Int.cast_sub] at hd
  have hl : (e.1 i:ℝ) ≤ y i := by exact_mod_cast (mem_rect.mp hy i).1
  have hu : (y i:ℝ) ≤ e.2 i := by exact_mod_cast (mem_rect.mp hy i).2
  refine le_trans ?_ (single_le_sum (f := fun j => face r x j (e.1 j) + face r x j (e.2 j))
    (fun _ _ => add_nonneg (face_nonneg hr ..) (face_nonneg hr ..)) (mem_univ i))
  rcases not_and_or.mp hi with hi|hi
  · have hi' : (x i:ℝ) < e.1 i := by exact_mod_cast lt_of_not_ge hi
    refine le_add_of_le_of_nonneg (face_le hr hx ?_) (face_nonneg hr ..)
    exact (abs_le.mpr (by constructor <;> linarith only [hi',hl,(abs_le.mp hd).1,(abs_le.mp hd).2]))
  have hi' : (e.2 i:ℝ) < x i := by exact_mod_cast lt_of_not_ge hi
  refine le_add_of_nonneg_of_le (face_nonneg hr ..) (face_le hr hx ?_)
  exact (abs_le.mpr (by constructor <;> linarith only [hi',hu,(abs_le.mp hd).1,(abs_le.mp hd).2]))

theorem face_cover (hr : 1 ≤ r) (K : Finset (Site × Site)) (x : Site) :
    root r (K.biUnion rect) x ^ 13 ≤ 1 + ∑ e ∈ K, wall r x e := by
  let S := K.biUnion rect
  have hu : 1 ≤ 1 + ∑ e ∈ K, wall r x e :=
    le_add_of_nonneg_right (sum_nonneg fun e _ => wall_nonneg hr _ _)
  by_cases hx : x ∈ S
  · rw [root_face hr,ratio,ite_eq_left hx,Real.one_rpow]
    exact hu
  have hm : radius r S x ∈ distances r S x := min'_mem _ _
  rcases mem_insert.mp hm with he|he
  · have he' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
    rw [root_face hr,ratio,ite_eq_right hx,he,max_eq_right he',
      div_self (by positivity : (r:ℝ) ≠ 0),Real.one_rpow]
    exact hu
  obtain ⟨y,hy,h⟩ := mem_image.mp he
  obtain ⟨e,he,hy'⟩ := mem_biUnion.mp hy
  have hx' : x ∉ rect e := fun h => hx (mem_biUnion.mpr ⟨e,he,h⟩)
  refine le_add_of_nonneg_of_le zero_le_one ?_
  exact (wall_le hr hx hx' hy' h).trans
    (single_le_sum (f := wall r x) (fun _ _ => wall_nonneg hr ..) he)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

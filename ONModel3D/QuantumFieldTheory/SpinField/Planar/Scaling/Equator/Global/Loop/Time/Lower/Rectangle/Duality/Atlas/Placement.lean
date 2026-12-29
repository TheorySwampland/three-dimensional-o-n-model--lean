module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Atlas

/-! Place the support of a finite rectangle and its exterior on the joined flat torus. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Atlas

open Filter UniqueCFT.Entropy
open Average.Defect (Layout)
open Light.Slab
open Recovery.Plane

private def clip (n : ℕ+) (x : ℤ) : Fin n.val :=
  if hx : 0 ≤ x ∧ x < (n.val : ℤ) then
    ⟨x.toNat,(Int.toNat_lt hx.1).mpr hx.2⟩
  else ⟨0,n.pos⟩

private theorem clip_int (n : ℕ+) {x : ℤ} (h : 0 ≤ x ∧ x < (n.val : ℤ)) :
    ((clip n x).val : ℤ) = x := by
  rw [clip,dite_eq_left h]
  exact Int.toNat_of_nonneg h.1

/-- The chosen inner site has the shifted width and height coordinates
whenever they lie in the inner tile. -/
def pick (g : Layout) (a c : ℕ+) (z : Sweep.Site) : (Defect.Cell.board g.d a g.u c false).Site :=
  inside g.d a g.u c (clip g.d (z 0+g.shift 0),clip g.u (z 1+g.shift 1))

/-- The origin of the unshifted coordinates in the periodic section. -/
def point (g : Layout) (a c : ℕ+) : Flat.Section (g.d+a) (g.u+c) :=
  Angular.sectionAt 0 g.shift

private theorem point_apply (g : Layout) (a c : ℕ+) (z : Sweep.Site) :
    Angular.sectionAt (point g a c) z =
      (((z 0+g.shift 0 : ℤ) : ZMod (g.d+a).val),((z 1+g.shift 1 : ℤ) : ZMod (g.u+c).val)) := by
  simp only [point,Angular.sectionAt,add_zero,Prod.mk_add_mk,Int.cast_add]

theorem pick_eq (g : Layout) (a c : ℕ+) (z : Sweep.Site)
    (j : Fin g.d.val) (i : Fin g.u.val)
    (hj : z 0+g.shift 0 = (j.val : ℤ)) (hi : z 1+g.shift 1 = (i.val : ℤ)) :
    pick g a c z = inside g.d a g.u c (j,i) := by
  have hclip (n : ℕ+) (i : Fin n.val) : clip n (i.val : ℤ) = i := by
    apply Fin.ext
    exact_mod_cast clip_int n ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr i.isLt⟩
  simp only [pick,hj,hi,hclip]

private theorem room {x n D R : ℤ} (hd : D ≤ n) (hr : 0 ≤ R)
    (h : |2*x-n|+32*R+2 ≤ D) : 0 ≤ x ∧ x < n := by
  have hn : |2*x-n| ≤ n-2 := by omega
  obtain ⟨hl,hu⟩ := abs_le.mp hn
  omega

variable {g : Layout} {J s₀ C M m : ℕ} {K : ℕ → ℝ} {r : ℝ}
  {B E : Finset Sweep.Site}

private theorem fitted_coord (h : g.Fits J K s₀ C M r m B E) {z : Sweep.Site}
    (hz : z ∈ Angular.edgeNeighbourhood B) :
    (0 ≤ z 0+g.shift 0 ∧ z 0+g.shift 0 < (g.d.val : ℤ)) ∧
      (0 ≤ z 1+g.shift 1 ∧ z 1+g.shift 1 < (g.u.val : ℤ)) := by
  have hD : g.D ≤ g.d.val := by have hx := h.geometry.x_margin; omega
  have hF : g.F ≤ g.u.val := by
    have hy := h.geometry.y_margin
    have hu := h.height_split
    omega
  obtain ⟨hx,hy⟩ := h.interior z hz
  exact ⟨room (Int.ofNat_le.mpr hD) (Int.natCast_nonneg _) hx,
    room (Int.ofNat_le.mpr hF) (Int.natCast_nonneg _) hy⟩

/-- Every site of the changed bonds is represented by the same periodic coordinate. -/
theorem place (h : g.Fits J K s₀ C M r m B E) (a c : ℕ+) (z : Sweep.Site)
    (hz : z ∈ Angular.edgeNeighbourhood B) :
    join g.d a g.u c (.inl (pick g a c z)) = Angular.sectionAt (point g a c) z := by
  obtain ⟨hx,hy⟩ := fitted_coord h hz
  rw [pick,left,point_apply]
  apply Prod.ext
  · change ((clip g.d (z 0+g.shift 0)).val : ZMod (g.d+a).val) = ((z 0+g.shift 0 : ℤ) : _)
    rw [← Int.cast_natCast,clip_int _ hx]
  · change ((clip g.u (z 1+g.shift 1)).val : ZMod (g.u+c).val) = ((z 1+g.shift 1 : ℤ) : _)
    rw [← Int.cast_natCast,clip_int _ hy]

private theorem int_eq_of_wrap {N : ℕ} {x y : ℤ} (h : x.natAbs+y.natAbs < N)
    (he : (x : ZMod N) = (y : ZMod N)) : x = y := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y N).mp he
  have hsmall : (y-x).natAbs < ((N : ℤ).natAbs) := by
    rw [Int.natAbs_natCast]
    exact (Int.natAbs_sub_le y x).trans_lt (by rwa [add_comm])
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hsmall)).symm

private theorem same_period {M N : ℕ} (h : M = N) {x y : ℤ}
    (he : (x : ZMod M) = (y : ZMod M)) : (x : ZMod N) = (y : ZMod N) :=
  h ▸ he

/-- For sufficiently large common periods, the exterior misses the whole inner tile. -/
theorem remote (h : g.Fits J K s₀ C M r m B E) :
    ∀ᶠ N : ℕ in atTop, ∀ a c : ℕ+, g.d.val+a.val = N → g.u.val+c.val = N →
      ∀ y ∈ E, ∀ x : (Defect.Cell.board g.d a g.u c false).Site,
        Angular.sectionAt (point g a c) y ≠ join g.d a g.u c (.inl x) := by
  let support := ∑ y ∈ E, ((y 0+g.shift 0).natAbs+(y 1+g.shift 1).natAbs)
  filter_upwards [eventually_gt_atTop (support+g.d.val+g.u.val)] with N hN a c ha hc y hy x
  intro he
  let p := (inside g.d a g.u c).symm x
  have hp : inside g.d a g.u c p = x := (inside g.d a g.u c).apply_symm_apply x
  rw [← hp,left,point_apply] at he
  have hs : (y 0+g.shift 0).natAbs+(y 1+g.shift 1).natAbs ≤ support :=
    Finset.single_le_sum (f := fun z : Sweep.Site =>
      (z 0+g.shift 0).natAbs+(z 1+g.shift 1).natAbs) (fun _ _ => Nat.zero_le _) hy
  have h₀ : (y 0+g.shift 0).natAbs + ((p.1.val : ℤ).natAbs) < N := by
    rw [Int.natAbs_natCast]
    have hp₀ := p.1.isLt
    omega
  have h₁ : (y 1+g.shift 1).natAbs + ((p.2.val : ℤ).natAbs) < N := by
    rw [Int.natAbs_natCast]
    have hp₁ := p.2.isLt
    omega
  have hx₀ : y 0+g.shift 0 = (p.1.val : ℤ) :=
    int_eq_of_wrap h₀ (same_period ha (by
      rw [Int.cast_natCast]
      exact congrArg Prod.fst he))
  have hx₁ : y 1+g.shift 1 = (p.2.val : ℤ) :=
    int_eq_of_wrap h₁ (same_period hc (by
      rw [Int.cast_natCast]
      exact congrArg Prod.snd he))
  apply h.exterior y hy
  rw [hx₀,hx₁]
  exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr p.1.isLt,Int.natCast_nonneg _,Int.ofNat_lt.mpr p.2.isLt⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Atlas
end

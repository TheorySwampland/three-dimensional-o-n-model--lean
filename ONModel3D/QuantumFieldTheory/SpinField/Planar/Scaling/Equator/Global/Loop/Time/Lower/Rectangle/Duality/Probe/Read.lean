module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Probe.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Atlas.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Light.Duality.Column.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Stretch.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Aperture
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Atlas.Placement
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Width

/-! The physical column reading at each probe has the prescribed time order and conjugation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open UniqueCFT.Entropy
open Average.Defect (Layout)
open Light.Slab
open Recovery.Plane.Balance.Heat.Board

variable {g : Layout} {J s₀ C M m n : ℕ} {K : ℕ → ℝ} {r : ℝ}
  {B E : Finset Sweep.Site}

private theorem layer_read (h : g.Fits J K s₀ C M r m B E) (hJ : 0 < J)
    (R : Plate.Probe n) (hB : R.sites ⊆ B) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (a c : ℕ+)
    (U : Space.Rect n g.T.val g.d g.u)
    (he : g.u.val = g.b₀.val/2+(g.h+1)+g.b₀.val/2)
    (i : Inner.Slot) (s : ℤ) (t : Fin g.T.val)
    (ht : (s : ZMod g.T.val) = ZMod.finEquiv g.T.val t)
    (z : Sweep.Site) (hz : z ∈ R.region) :
    (probes g R p).layer g.T g.d g.h (Inner.middle n g.T g.d g.u g.h (g.b₀.val/2) he U) i s z =
      (if i.1 = 0 then (Column.pair g.d a g.u c n U t).1 else (Column.pair g.d a g.u c n U t).2)
        (Atlas.pick g a c z) := by
  have hzB : z ∈ Angular.edgeNeighbourhood B := neighbourhood_mono hB hz
  have hx := (Atlas.fitted_coord h hzB).1
  let j : Fin g.d.val :=
    ⟨(z 0+g.shift 0).toNat,(Int.toNat_lt hx.1).mpr hx.2⟩
  have hj : (j.val : ℤ) = z 0+g.shift 0 := Int.toNat_of_nonneg hx.1
  let y := (probePose g i).atSite z 1
  have hz' : z ∈ ((probes g R p).probe i).region := by rwa [probes_region]
  have hy := (probes_fit h hJ R p hB).height i z hz'
  change |2*y-((g.h : ℤ)+1)|+32*(g.R' : ℤ) ≤ (g.F : ℤ) at hy
  have hm : (g.F : ℤ)+32*(g.R' : ℤ) ≤ (g.h : ℤ)+1 := by
    exact_mod_cast h.geometry.y_margin
  have hR : 0 < (g.R' : ℤ) := by
    exact_mod_cast (Nat.mul_pos hJ h.order_pos).trans_le h.guard
  have hy' : 0 ≤ y ∧ y ≤ (g.h : ℤ) := by
    have hbound : |2*y-((g.h : ℤ)+1)| ≤ (g.h : ℤ)-1 := by omega
    obtain ⟨hlo,hhi⟩ := abs_le.mp hbound
    omega
  let q := Angular.cellIndex g.h y
  have hq : (q.val : ℤ) = y := by
    rw [show q.val = y.toNat from Angular.cellIndex_val hy'.2,Int.toNat_of_nonneg hy'.1]
  let k : Fin g.u.val := ⟨g.b₀.val/2+q.val,by have hh := q.isLt; omega⟩
  have hk : (k.val : ℤ) = z 1+g.shift 1 := by
    change ((g.b₀.val/2+q.val : ℕ) : ℤ) = _
    rw [Nat.cast_add,hq]
    change ((g.b₀.val/2 : ℕ) : ℤ) + (probePose g i).atSite z 1 = _
    rw [probePose_y]
    omega
  have hpick := Atlas.pick_eq g a c z j k hj.symm hk.symm
  change Space.spread n g.T g.d (fun x => U x k)
    ((s : ZMod g.T.val),((probePose g i).atSite z 0 : ZMod (2*g.d).val)) = _
  rw [ht,hpick,probePose_x]
  by_cases hi : i.1 = 0
  · simp only [ite_eq_left hi]
    rw [← hj,Int.cast_natCast,← Space.width_left_cast,Space.spread_left,Column.pair_left]
  · simp only [ite_eq_right hi]
    have hwidth : 2*(g.d.val : ℤ)-1-(z 0+g.shift 0) = ((g.d.val+j.rev.val : ℕ) : ℤ) := by
      rw [← hj,Fin.val_rev]
      have hlt := j.isLt
      omega
    rw [hwidth,Int.cast_natCast,← Space.width_right_cast,Space.spread_right,Column.pair_right]

set_option maxHeartbeats 500000 in
/-- An insertion in the open cylinder reads the corresponding sheet columns,
with the time order and conjugation specified by its two slot indices. -/
theorem probe_read (h : g.Fits J K s₀ C M r m B E) (hJ : 0 < J)
    (R : Plate.Probe n) (hB : R.sites ⊆ B) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (a c : ℕ+)
    (U : Space.Rect n g.T.val g.d g.u)
    (he : g.u.val = g.b₀.val/2+(g.h+1)+g.b₀.val/2)
    (i : Inner.Slot) (j : ℤ) (t : Fin g.T.val)
    (ht : (t.val : ℤ) = if i.2 = 0 then 2*(g.L : ℤ)-2*j else 6*(g.L : ℤ)-1+2*j) :
    let M := Inner.middle n g.T g.d g.u g.h (g.b₀.val/2) he U
    let Z := Column.pair g.d a g.u c n U
    (probes g R p).insertion g.T g.d g.h M i j =
      let read := fun x y => R.read (x ∘ Atlas.pick g a c) (y ∘ Atlas.pick g a c)
      let X := if i.1 = 0 then (Z t).1 else (Z t).2
      let Y := if i.1 = 0 then (Z (t+1)).1 else (Z (t+1)).2
      let v := if i.2 = 0 then read X Y else read Y X
      if i.1 = i.2 then v else star v := by
  let F := probes g R p
  let M := Inner.middle n g.T g.d g.u g.h (g.b₀.val/2) he U
  let Z := Column.pair g.d a g.u c n U
  let read := fun x y => R.read (x ∘ Atlas.pick g a c) (y ∘ Atlas.pick g a c)
  let X := if i.1 = 0 then (Z t).1 else (Z t).2
  let Y := if i.1 = 0 then (Z (t+1)).1 else (Z (t+1)).2
  let s := F.start i j
  have hs : s = (t.val : ℤ) := by
    rw [ht]
    by_cases hi : i.2 = 0 <;> simp [s,F,Inner.Family.start,probes,hi,sub_eq_add_neg]
  have ht₀ : (s : ZMod g.T.val) = ZMod.finEquiv g.T.val t := by
    rw [hs,Int.cast_natCast,Space.finEquiv_cast]
  have ht₁ : ((s+1 : ℤ) : ZMod g.T.val) = ZMod.finEquiv g.T.val (t+1) := by
    rw [Int.cast_add,Int.cast_one,ht₀,map_add,map_one]
  let u := F.layer g.T g.d g.h M i s
  let v := F.layer g.T g.d g.h M i (s+1)
  have hx : ∀ z ∈ R.region, u z = (X ∘ Atlas.pick g a c) z :=
    layer_read h hJ R hB p a c U he i s t ht₀
  have hy : ∀ z ∈ R.region, v z = (Y ∘ Atlas.pick g a c) z :=
    layer_read h hJ R hB p a c U he i (s+1) (t+1) ht₁
  have hforward : R.read u v = read X Y :=
    R.read_congr hx (fun z hz => hy z (R.sites_subset_region hz))
  have hreverse : R.read v u = read Y X :=
    R.read_congr hy (fun z hz => hx z (R.sites_subset_region hz))
  have hread (x y : Sweep.Site → Angular.Bits n) :
      (F.probe i).read x y = if i.1 = i.2 then R.read x y else star (R.read x y) := by
    change (if i.1 = i.2 then R else R.conjugate).read x y = _
    by_cases hi : i.1 = i.2
    · simp only [ite_eq_left hi]
    · simp only [ite_eq_right hi,Plate.Probe.read_conjugate]
  change (if F.rev i then (F.probe i).read v u else (F.probe i).read u v) =
    if i.1 = i.2 then (if i.2 = 0 then read X Y else read Y X)
      else star (if i.2 = 0 then read X Y else read Y X)
  rw [hread,hread,hforward,hreverse,show F.rev i = decide (i.2 ≠ 0) from rfl]
  by_cases hi : i.2 = 0 <;> simp [hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end

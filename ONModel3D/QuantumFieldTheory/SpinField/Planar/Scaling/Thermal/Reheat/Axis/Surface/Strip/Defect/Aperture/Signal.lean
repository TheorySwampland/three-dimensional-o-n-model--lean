module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Light.Duality.Signal

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Light.Duality.Signal.Expansion
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Probe.Read
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Width
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Atlas.Placement

/-! Match the four thermal insertions with their signed displacement sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect

open Matrix
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Lower.Duality
open Planar.Recovery.Plane.Balance.Heat.Board
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

set_option synthInstance.maxSize 1024


open UniqueCFT.Entropy
open Equator.Loop.Time.Lower.Average.Defect (Layout)
open Equator.Loop.Time.Light.Slab.Cancellation (offsets mem_offsets)
open Equator.Loop.Time.Lower.Duality.Signal (all_slots filters)
open Equator.Loop.Time.Lower.Duality.Side (pulse pulse_product)
open Planar.Recovery.Plane.Defect

section
variable {m H : ℕ} {p : (ℤ → ℂ) →ₗ[ℂ] ℂ}

/-- The four offsets have independent coefficients. Reflection of
exactly one coordinate conjugates the corresponding coefficient. -/
theorem expansion {n : ℕ} (g : Layout) (R : Plate.Probe n) (hp : Cancellation m H p)
    (x : Fin (g.h+1) → Flat.Layer n g.T (2*g.d)) :
    let F := probes g R p
    let f := Strip.Inner.insertion β F g.T g.d g.h x
    Strip.Inner.value β F g.T g.d g.h x =
      ∑ j ∈ offsets m, ∑ r ∈ offsets m, ∑ s ∈ offsets m, ∑ t ∈ offsets m,
        (p (Pi.single j 1) * star (p (Pi.single r 1)) * star (p (Pi.single s 1)) *
          p (Pi.single t 1)) *
        (f (0,0) j * f (1,0) r * (f (0,1) s * f (1,1) t)) := by
  dsimp only [Strip.Inner.value]
  rw [all_slots]
  exact Equator.Loop.Time.Lower.Duality.Signal.filters hp (Strip.Inner.insertion β (probes g R p) g.T g.d g.h x)

end

variable {g : Layout} {J s₀ C M m n H : ℕ} {K : ℕ → ℝ} {ρ : ℝ}
  {B E : Finset Sweep.Site}

set_option maxHeartbeats 500000 in
/-- An insertion in the open cylinder reads the corresponding sheet columns,
with the time order and conjugation specified by its two slot indices. -/
theorem probe_read (h : g.Fits J K s₀ C M ρ m B E) (hJ : 0 < J)
    (R : Plate.Probe n) (hB : R.sites ⊆ B) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (a c : ℕ+)
    (U : Space.Rect n g.T.val g.d g.u)
    (he : g.u.val = g.b₀.val/2+(g.h+1)+g.b₀.val/2)
    (i : Inner.Slot) (j : ℤ) (t : Fin g.T.val)
    (ht : (t.val : ℤ) = if i.2 = 0 then 2*(g.L : ℤ)-2*j else 6*(g.L : ℤ)-1+2*j) :
    let M := Inner.middle n g.T g.d g.u g.h (g.b₀.val/2) he U
    let Z := Column.pair g.d a g.u c n U
    Strip.Inner.insertion β (probes g R p) g.T g.d g.h M i j =
      let read := fun x y => Strip.Plate.read β R (x ∘ Atlas.pick g a c) (y ∘ Atlas.pick g a c)
      let X := if i.1 = 0 then (Z t).1 else (Z t).2
      let Y := if i.1 = 0 then (Z (t+1)).1 else (Z (t+1)).2
      let v := if i.2 = 0 then read X Y else read Y X
      if i.1 = i.2 then v else star v := by
  let F := probes g R p
  let M := Inner.middle n g.T g.d g.u g.h (g.b₀.val/2) he U
  let Z := Column.pair g.d a g.u c n U
  let read := fun x y => Strip.Plate.read β R (x ∘ Atlas.pick g a c) (y ∘ Atlas.pick g a c)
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
  have hforward : Strip.Plate.read β R u v = read X Y :=
    Strip.Plate.read_congr β R hx (fun z hz => hy z (R.sites_subset_region hz))
  have hreverse : Strip.Plate.read β R v u = read Y X :=
    Strip.Plate.read_congr β R hy (fun z hz => hx z (R.sites_subset_region hz))
  have hread (x y : Sweep.Site → Angular.Bits n) :
      Strip.Plate.read β (F.probe i) x y = if i.1 = i.2 then Strip.Plate.read β R x y else star (Strip.Plate.read β R x y) := by
    change Strip.Plate.read β (if i.1 = i.2 then R else R.conjugate) x y = _
    by_cases hi : i.1 = i.2
    · simp only [ite_eq_left hi]
    · simp only [ite_eq_right hi,Strip.Plate.read_conjugate]
  change (if F.rev i then Strip.Plate.read β (F.probe i) v u else Strip.Plate.read β (F.probe i) u v) =
    if i.1 = i.2 then (if i.2 = 0 then read X Y else read Y X)
      else star (if i.2 = 0 then read X Y else read Y X)
  rw [hread,hread,hforward,hreverse,show F.rev i = decide (i.2 ≠ 0) from rfl]
  by_cases hi : i.2 = 0 <;> simp [hi]

/-- The filtered product around the time circle is exactly the value
on the four marked coordinates of the middle strip. -/
theorem signal (h : g.Fits J K s₀ C M ρ m B E) (hJ : 0 < J)
    (R : Plate.Probe n) (hB : R.sites ⊆ B) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ)
    (hp : Cancellation m H p) (a c : ℕ+) (U : Space.Rect n g.T.val g.d g.u)
    (he : g.u.val = g.b₀.val/2+(g.h+1)+g.b₀.val/2) :
    let d := Cell.board g.d a g.u c false
    let read := fun x y => Strip.Plate.read β R (x ∘ Atlas.pick g a c) (y ∘ Atlas.pick g a c)
    let Z := Column.pair g.d a g.u c n U
    (∑ j ∈ offsets m, ∑ r ∈ offsets m, ∑ s ∈ offsets m, ∑ t ∈ offsets m,
        (p (Pi.single j 1) * star (p (Pi.single r 1)) * star (p (Pi.single s 1)) *
          p (Pi.single t 1)) *
        ∏ i : Fin g.T.val, pulse d n read g.L j r s t i.val (Z i) (Z (i+1))) =
      Strip.Inner.value β (probes g R p) g.T g.d g.h
        (Inner.middle n g.T g.d g.u g.h (g.b₀.val/2) he U) := by
  intro d read Z
  rw [expansion β g R hp]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun r hr =>
    Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => congrArg₂ (· * ·) rfl ?_
  have hpulse := h.period
  have hfirst (x : ℤ) (hx : x ∈ offsets m) :
      ∃ i : Fin g.T.val, (i.val:ℤ) = 2*(g.L:ℤ) - 2*x := by
    have := (mem_offsets.mp hx).trans_lt h.depth_room
    exact ⟨⟨(2*(g.L:ℤ) - 2*x).toNat,by omega⟩,Int.toNat_of_nonneg (by omega)⟩
  have hlast (x : ℤ) (hx : x ∈ offsets m) :
      ∃ i : Fin g.T.val, (i.val:ℤ) = 6*(g.L:ℤ) - 1 + 2*x := by
    have := (mem_offsets.mp hx).trans_lt h.depth_room
    exact ⟨⟨(6*(g.L:ℤ) - 1 + 2*x).toNat,by omega⟩,Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨i₁,h₁⟩ := hfirst j hj
  obtain ⟨i₂,h₂⟩ := hfirst r hr
  obtain ⟨i₃,h₃⟩ := hlast s hs
  obtain ⟨i₄,h₄⟩ := hlast t ht
  rw [pulse_product d n read Z i₁ i₂ i₃ i₄ h₁ h₂ h₃ h₄]
  have hv := probe_read β h hJ R hB p a c U he
  rw [hv (0,0) j i₁ (by simpa using h₁),hv (1,0) r i₂ (by simpa using h₂),
    hv (0,1) s i₃ (by simpa using h₃),hv (1,1) t i₄ (by simpa using h₄)]
  simp [read,Z]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect
end

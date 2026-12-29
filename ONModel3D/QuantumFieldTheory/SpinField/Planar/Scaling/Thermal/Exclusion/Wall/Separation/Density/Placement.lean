module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Charge

/-! A single box pays both transverse and normal mirror costs.
For two boxes the normal separation is preserved by any independent
translations in a second coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (reflected free_at_chi)
open PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Shell.Slide

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {P : ι → Pair} {D : ι → Set Site}
    {B C : ℝ} {i k : Fin 3} {a b d e : ι → ℤ} {q : ℕ}

open Stress.Fixed (prediction prediction_nonneg)
open Stress.Fixed.Construction Stress.Fixed.Construction.Transfer
open QFTInfra.LatticeMaximalCorrelation (Normal shift)

variable {r m : ℕ} {x y : Site} {X Y : Reading} {c : ℤ}

namespace AtSite

theorem low (h : AtSite r B x X) (ha : x i + r ≤ c) : Local (lower i c) X := by
  obtain ⟨U,hU,hs,_,rfl⟩ := h
  have h₀ : Local (box r : Set Site) U := ⟨hU,_,(box r).finite_toSet,Set.Subset.rfl,hs⟩
  apply h₀.pull (x + ·)
  intro w hw
  change x i + w i ≤ c
  exact (add_le_add_right ((PhaseDiagram.Pressure.box_mem_iff _ _).mp hw i).2 _).trans ha

theorem high (h : AtSite r B x X) (ha : c + r ≤ x i) : Local (upper i c) X := by
  obtain ⟨U,hU,hs,_,rfl⟩ := h
  have h₀ : Local (box r : Set Site) U := ⟨hU,_,(box r).finite_toSet,Set.Subset.rfl,hs⟩
  apply h₀.pull (x + ·)
  intro w hw
  change c ≤ x i + w i
  have := ((PhaseDiagram.Pressure.box_mem_iff _ _).mp hw i).1
  omega

theorem pay (h : AtSite r B x X) (hp : Price 1 r B C)
    (ha : x i + 32*r ≤ c ∨ c + 32*r ≤ x i) :
    pair (freeState betaChi) i c X X ≤ C := by
  obtain ⟨U,hU,hs,hb,rfl⟩ := h
  have hx : Apart (fun _ : Fin 1 => x) r :=
    fun _ _ h => (h (Subsingleton.elim ..)).elim
  have hy : QFTInfra.LatticeMaximalCorrelation.shift x U =
      group (fun _ : Fin 1 => U) (fun _ => x) Finset.univ := by
    funext σ
    rw [group,Fin.prod_univ_one]
    rfl
  rw [hy]
  exact hp i c _ _ (fun _ => ⟨hU,hs,hb⟩) hx
    (ha.imp (fun hh _ => hh) (fun hh _ => hh))

theorem advance (h : AtSite r B x X) (k : Fin 3) (s : ℕ) :
    AtSite r B (Pi.single k (s:ℤ) + x) (push k s X) := by
  obtain ⟨U,hU,hs,hb,rfl⟩ := h
  refine ⟨U,hU,hs,hb,?_⟩
  rw [push,QFTInfra.LatticeMaximalCorrelation.shift_shift]

theorem together (hx : AtSite r B x X) (hy : AtSite r B y Y)
    (hp : Price 2 r B C) (hh : x i + 16*r < y i)
    (hx' : c + 32*r ≤ x k) (hy' : c + 32*r ≤ y k)
    {D : Set Site} (hd : D ⊆ lower k c) : Side k D (X*Y) C := by
  refine ⟨c,hd,local_mul (hx.high (by omega)) (hy.high (by omega)),?_⟩
  obtain ⟨U,hU,hs,hb,rfl⟩ := hx
  obtain ⟨V,hV,ht,hb',rfl⟩ := hy
  let z : Fin 2 → Site := ![x,y]
  let F : Fin 2 → Reading := ![U,V]
  have hu : QFTInfra.LatticeMaximalCorrelation.shift x U *
      QFTInfra.LatticeMaximalCorrelation.shift y V = group F z Finset.univ := by
    funext σ
    rw [group,Fin.prod_univ_two]
    rfl
  rw [hu]
  apply hp
  · intro j
    fin_cases j
    · exact ⟨hU,hs,hb⟩
    · exact ⟨hV,ht,hb'⟩
  · intro a b hab
    have hxy := apart_axis hh
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact hxy
    · rw [dist_comm]
      exact hxy
    · exact (hab rfl).elim
  · right
    intro j
    fin_cases j
    · exact hx'
    · exact hy'

end AtSite

theorem distant {p : Pair} {D : Set Site} {n : ℕ} (hik : i ≠ k)
    (hx : AtSite r B x p.Y) (hy : AtSite r B y p.X)
    (hp : Price 2 r B C) (hh : x i + 16*r < y i)
    (hx' : c + 32*r ≤ (q*n:ℕ) + x k) (hy' : c + 32*r ≤ (q*n:ℕ) + y k)
    (hd : D ⊆ lower k c) : Distant k D p n q C := by
  intro s t hs _ ht _
  refine (hx.advance k s).together (i := i) (hy.advance k t) hp ?_ ?_ ?_ hd
  · simpa only [Pi.add_apply, Pi.single_eq_of_ne hik, zero_add] using hh
  · rw [Pi.add_apply, Pi.single_eq_same]
    exact hx'.trans (add_le_add_left (Int.ofNat_le.mpr hs) _)
  · rw [Pi.add_apply, Pi.single_eq_same]
    exact hy'.trans (add_le_add_left (Int.ofNat_le.mpr ht) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end

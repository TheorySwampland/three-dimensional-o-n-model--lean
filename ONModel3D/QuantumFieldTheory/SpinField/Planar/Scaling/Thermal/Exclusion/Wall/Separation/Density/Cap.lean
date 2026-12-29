module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.CompactSlab

/-! A single plane separates a patch of the intermediate shell from
both points. Its orientation may vary from one patch to the next. -/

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
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift)

variable {B C : ℝ} {i k : Fin 3} {r : ℕ} {x y : Site} {X Y A Z : Reading}
    {E : Finset Site} {c : ℤ}

open Stress.Fixed.Construction Stress.Fixed.Construction.Transfer

/-- Either side of an axis plane may contain the patch. -/
def Cap (r : ℕ) (x y : Site) (E : Finset Site) : Prop :=
  ∃ (i : Fin 3) (c : ℤ),
    (x i + 32*r ≤ c ∧ y i + 32*r ≤ c ∧ (E : Set Site) ⊆ upper i c) ∨
    (c + 32*r ≤ x i ∧ c + 32*r ≤ y i ∧ (E : Set Site) ⊆ lower i c)

def PatchBound (Z : Reading) (E : Finset Site) (C : ℝ) : Prop :=
  ∀ A : Reading, Valid A → DependsOn A (E : Set Site) →
    (∫ σ, Z σ * A σ ∂vacuum)^2 ≤ C * ∫ σ, A σ ∂vacuum

private theorem low_price (hx : AtSite r B x X) (hy : AtSite r B y Y)
    (hp : Price 2 r B C) (hh : x i + 16*r < y i)
    (hx' : x k + 32*r ≤ c) (hy' : y k + 32*r ≤ c) :
    pair (freeState betaChi) k c (X*Y) (X*Y) ≤ C := by
  obtain ⟨U,hU,hs,hb,rfl⟩ := hx
  obtain ⟨V,hV,ht,hb',rfl⟩ := hy
  let z : Fin 2 → Site := ![x,y]
  let F : Fin 2 → Reading := ![U,V]
  have hu : shift x U * shift y V = group F z Finset.univ := by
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
  · left
    intro j
    fin_cases j
    · exact hx'
    · exact hy'

theorem Cap.bound (h : Cap r x y E) (hx : AtSite r B x X) (hy : AtSite r B y Y)
    (hp : Price 2 r B C) (hc : 0 ≤ C) (hh : x i + 16*r < y i) :
    PatchBound (X*Y) E C := by
  intro A ha hs
  have hu := (reflected free_at_chi).1
  have hm : IsBoundedObservable A := ⟨ha.1,1,ha.abs⟩
  obtain ⟨k,c,hd⟩ := h
  have hb : pair (freeState betaChi) k c A A ≤ ∫ σ, A σ ∂vacuum :=
    integral_mono ((hm.mul (bounded_flip hm k c)).integrable (freeState betaChi))
      (ha.int vacuum) fun σ => mul_le_of_le_one_right (ha.2 σ).1 (ha.2 _).2
  change raw (freeState betaChi) (X*Y) A ^ 2 ≤ _
  rcases hd with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
  · have hA : Local (upper k c) A := ⟨hm,E,E.finite_toSet,h₃,hs⟩
    have hZ : Local (lower k c) (X*Y) :=
      local_mul (hx.low (by omega)) (hy.low (by omega))
    exact (pair_sq_le hu (le_refl c) hZ hA).trans
      (mul_le_mul (low_price hx hy hp hh h₁ h₂) hb (hA.nonneg hu le_rfl) hc)
  obtain ⟨b,hd,hZ,hb'⟩ := hx.together hy hp hh h₁ h₂ h₃
  have hA : Local (lower k b) A := ⟨hm,E,E.finite_toSet,hd,hs⟩
  rw [raw_comm,mul_comm C]
  refine (pair_sq_le hu (le_refl b) hA hZ).trans ?_
  refine mul_le_mul ?_ hb' (hZ.nonneg hu le_rfl) (integral_nonneg fun σ => (ha.2 σ).1)
  exact integral_mono ((hm.mul (bounded_flip hm k b)).integrable (freeState betaChi))
    (ha.int vacuum) fun σ => mul_le_of_le_one_right (ha.2 σ).1 (ha.2 _).2

theorem AtSite.offset (h : AtSite r B x X) (v : Site) :
    AtSite r B (v+x) (shift v X) := by
  obtain ⟨A,hA,hs,hp,rfl⟩ := h
  exact ⟨A,hA,hs,hp,shift_shift ..⟩

theorem Loaded.cap {a e : ℤ} {p : Pair} (h : Loaded i a e x y r B p)
    (hik : i ≠ k) (ha : a ≤ e) (hr : 0 < r) (hp : Price 2 r B C) (hc : 0 ≤ C)
    (s z : ℕ) (hd : Cap r (Pi.single k ((s:ℤ)-z) + x) y E) :
    PatchBound (cluster k p s z) E C := by
  rw [cluster,← Pi.single_sub]
  apply hd.bound (i := i) (h.low.offset _) h.high hp hc
  rw [Pi.add_apply,Pi.single_eq_of_ne hik]
  have := h.below
  have := h.above
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end

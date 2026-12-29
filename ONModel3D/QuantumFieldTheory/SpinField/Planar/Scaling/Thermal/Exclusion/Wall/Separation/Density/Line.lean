module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Tip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Tube

/-! Trimming a strip leaves all untouched patches available. The
record inside its neighborhood is thus complete off the strip, and
all recorded sites in that neighborhood lie on one plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

variable {D S J I : Finset Site} {E : Set Site} {Z : Reading}
    {n m v w : ℕ} {C ε : ℝ}

open Recovery.Block.Compact.Cut (thick mem_thick)

def LineCost (n w v : ℕ) (ε : ℝ) : Prop :=
  ∀ (i k : Fin 3), i ≠ k → ∀ (a b : ℤ) (J P Q : Finset Site),
    (∀ x ∈ J, x i = a) →
    (∀ x ∈ P, x i = a ∧ |x k - b| ≤ 4*(w:ℤ) ∧ x ∈ box (4*n)) →
    (∀ x : Site, x i = a → ∀ y ∈ P, dist x y ≤ v → x ∈ J ∨ |x k - b| ≤ 4*(w:ℤ)) →
    (∀ x ∈ P, ∀ y ∈ Q, (v:ℝ) ≤ dist x y) →
    Layer.cmi (freeState betaChi) J P Q ≤ ε^2/4

def Stays (n w : ℕ) (D : Finset Site) : Prop :=
  D ⊆ surface n ∧ ∀ x ∈ surface n, Clear n w x → x ∈ D

private theorem support (S : Finset Site) (v : ℕ) : S ⊆ thick S v := by
  intro x hx
  exact mem_thick.mpr ⟨x,hx,by simp⟩

private theorem away (S : Finset Site) (v : ℕ) :
    ∀ x ∈ S, ∀ y ∈ rim (thick S v), (v:ℝ) ≤ dist x y := by
  intro x hx y hy
  rw [dist_comm]
  exact le_of_not_gt fun h => rim_out (thick S v) hy (mem_thick.mpr ⟨x,hx,h.le⟩)

private theorem nearby {x y : Site} {p : Line} (hy : Strip n w v p y)
    (hv : 2*v < n) (hw : 4*w ≤ v)
    (hx : x p.1.val.1 = signed p.2.1 (4*(n:ℤ))) (hd : dist x y ≤ v) :
    x ∈ surface n := by
  have hi : |x p.1.val.1| = 4*(n:ℤ) := by rw [hx,signed_abs _ (by omega)]
  have ht (j) := Stiffness.Geometry.dist_le_iff.mp hd j
  have hu (j) : |x j| ≤ 4*(n:ℤ) := by
    by_cases h₁ : j = p.1.val.1
    · rw [h₁,hi]
    have := abs_le.mp ((abs_abs_sub_abs_le_abs_sub (x j) (y j)).trans (ht j))
    by_cases h₂ : j = p.1.val.2
    · subst j
      have hh := (abs_abs_sub_abs_le_abs_sub _ _).trans hy.2.1
      rw [signed_abs _ (by omega),abs_le] at hh
      omega
    have := (hy.2.2 j h₁ h₂).1
    omega
  refine Finset.mem_filter.mpr
    ⟨(PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun j => ?_,p.1.val.1,hi⟩
  have := abs_le.mp (hu j)
  omega

theorem line_step (hp : Paid n Z C) (hv : 2*v < n) (hw : 4*w ≤ v)
    (he : LineCost n w v ε) (hd : Stays n w D) (p : Line) :
    ∃ S : Finset Site, Erasable Z C ε D S ∧ Stays n w (D \ S) ∧
      ∀ x ∈ D \ S, ¬ Strip n w v p x := by
  classical
  let S := D.filter (Strip n w v p)
  let I := thick S v
  let J := record D I S
  let a := signed p.2.1 (4*(n:ℤ))
  let b := signed p.2.2 (3*(n:ℤ))
  have hh (x) (hx : x ∈ S) : Strip n w v p x := (Finset.mem_filter.mp hx).2
  have ha : 3*(n:ℤ) ≤ |a| := by
    unfold a
    rw [signed_abs _ (by omega)]
    omega
  have h₀ := hp I (far_tube (by omega : v+1 ≤ n) p.1.val.1 ha (fun x hx => (hh x hx).1))
  have h₁ (x) (hx : x ∈ J) : x p.1.val.1 = a := by
    obtain ⟨hx,_⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hx,hI⟩ := Finset.mem_inter.mp hx
    obtain ⟨y,hy,hy'⟩ := mem_thick.mp hI
    exact ((hh y hy).tube hv hw (hd.1 hx) hy').1
  have h₂ (x) (hx : x ∈ S) : x p.1.val.1 = a ∧
      |x p.1.val.2 - b| ≤ 4*(w:ℤ) ∧ x ∈ box (4*n) :=
    ⟨(hh x hx).1,(hh x hx).2.1,(on_surface (hd.1 (Finset.mem_filter.mp hx).1)).1⟩
  have h₃ (x : Site) (hx : x p.1.val.1 = a) (y) (hy : y ∈ S) (hz : dist x y ≤ v) :
      x ∈ J ∨ |x p.1.val.2 - b| ≤ 4*(w:ℤ) := by
    have ht := nearby (hh y hy) hv hw hx hz
    rcases ((hh y hy).tube hv hw ht hz).2 with hu|hu
    · left
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
        ⟨hd.2 x ht hu,mem_thick.mpr ⟨y,hy,hz⟩⟩,fun h => (hh x h).occupied hu⟩
    exact .inr hu
  refine ⟨S,⟨I,support S v,h₀.1,h₀.2,he _ _ p.1.property a b J S (rim I) h₁ h₂ h₃
    (away S v)⟩,⟨Finset.sdiff_subset.trans hd.1,?_⟩,?_⟩
  · exact fun x hx hu => Finset.mem_sdiff.mpr ⟨hd.2 x hx hu,fun h => (hh x h).occupied hu⟩
  exact fun x hx h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr
    ⟨(Finset.mem_sdiff.mp hx).1,h⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell
end

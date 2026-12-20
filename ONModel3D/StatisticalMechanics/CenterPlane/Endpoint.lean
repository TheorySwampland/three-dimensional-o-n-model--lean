module

public import ONModel3D.StatisticalMechanics.CenterPlane.Advance
public import ONModel3D.StatisticalMechanics.CenterPlane.Extension
public import ONModel3D.StatisticalMechanics.CenterPlane.Completion
public import ONModel3D.StatisticalMechanics.CenterPlane.Radial

/-! The two endpoint conditions in center-plane/diamond.md, formulas (3)–(5).
The finite-window vector is a difference of *unnormalized* first moments.
Both denominators agree and are everywhere strictly positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {k l : Fin 3} {D : Finset Site} {x : Site}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}
variable {a : Site} {r : ℕ}

def KnownBand (β : ℝ) (k l : Fin 3)
    (μ ν : ProbabilityMeasure (SpinConfiguration N)) (r : ℕ) : Prop :=
  ∀ y ∈ band k l r, Known β k μ ν y

def discrepancy (β : ℝ) (μ ν : ProbabilityMeasure (SpinConfiguration N))
    (D : Finset Site) (σ : SpinConfiguration N) (y : Site) : SpinSpace N :=
  let v : Pattern N D := fun i => σ i.val
  vector (pinCLM β ν D v - pinCLM β μ D v) y

namespace KnownBand

variable (h : KnownBand β k l μ ν r) (c : Comparison β k μ ν) (hβ : 0 < β) (hkl : k ≠ l)
include h c hβ hkl

theorem agrees : AgreesOn μ.toMeasure ν.toMeasure (cap k l r) :=
  advance_plain hβ c.left c.right hkl (c.upper_plain (I := band k l r) hβ (fun _ hy => hy.1) h)

theorem weighted (hx : x ∈ plane k) (hl : |x l| = (r:ℤ)) (u : Rot N) :
    AgreesOn (reweight μ.toMeasure (normalWeight β k x u))
      (reweight ((atSiteRatio β k μ ν x u).law ν) (normalWeight β k x u))
      (cap k l r) :=
  advance_ratio hβ c.left c.right hkl hx hl u _ (c.upper_normal (I := band k l r) hβ
    (fun _ hy => hy.1) h hx (fun hy => hy.2.ne hl) u)

theorem pin_le (hx : x ∈ plane k) (hl : |x l| = (r:ℤ)) (hd : (D:Set Site) ⊆ cap k l r)
    (v : Pattern N D) (u : Rot N) :
    pin β μ D (normalWeight β k x u) v ≤ pin β ν D (normalWeight β k x u) v :=
  pin_le_of_ratio c.left c.right _ _ (normalWeight_pos _ _ _ _)
    ((h.weighted c hβ hkl hx hl u).mono hd) v

theorem span (hx : x ∈ plane k) (hl : |x l| = (r:ℤ)) (hd : (D:Set Site) ⊆ cap k l r)
    (hm : x ∈ D) (σ : SpinConfiguration N) :
    discrepancy β μ ν D σ (x + Pi.single k 1) ∈ ℝ ∙ (σ x).val :=
  vector_mem_span_of_pin_le c.left c.right ((h.agrees c hβ hkl).mono hd) hβ hm
    (h.pin_le c hβ hkl hx hl hd (fun i => σ i.val))

theorem known_of_completion (hx : x ∈ plane k) (hl : |x l| = (r:ℤ))
    (hd : (D:Set Site) ⊆ cap k l r) (hm : x ∈ D)
    (he : ∀ τ : SpinConfiguration N, ∃ σ, Set.EqOn σ τ (plane k) ∧
      discrepancy β μ ν D σ (x + Pi.single k 1) = 0) :
    Known β k μ ν x := by
  intro u
  refine integral_eq_of_completion c.left c.right _ _ (normalWeight_pos _ _ _ _)
    ((h.weighted c hβ hkl hx hl u).mono hd) ?_
  intro τ
  obtain ⟨σ,hσ,hz⟩ := he τ
  exact ⟨σ,hσ,pin_eq_of_vector_zero c.left c.right ((h.agrees c hβ hkl).mono hd)
    hβ hm (h.pin_le c hβ hkl hx hl hd (fun i => σ i.val)) hz u⟩

end KnownBand

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end

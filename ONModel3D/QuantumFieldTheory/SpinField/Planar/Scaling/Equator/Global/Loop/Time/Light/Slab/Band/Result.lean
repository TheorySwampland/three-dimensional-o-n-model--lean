module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Strip
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Strip.Estimate
import Mathlib.Tactic.Linarith

/-! # From the finite reflected cell to the physical strip test -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit block mem_block)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)
open Word (incidentSites)
open scoped Topology Matrix.Norms.L2Operator


open Frequency
open Light.Plane (GapEstimate StripTest strip_of_estimate)

variable {ν : ProbabilityMeasure Config}

private theorem bounded {A : Finset Sweep.Site} {C r : ℝ} {B : ℕ}
    (h : ∀ x ∈ A, ∀ k : Fin 2, |(x k:ℝ)| ≤ C*r)
    (hb : C*r+1 ≤ B) (d : ℕ) :
    ∀ z ∈ incidentSites (block d A), ∀ k : Fin 2, |z k| ≤ B := by
  intro z hz k
  obtain ⟨x,hx,he⟩ := block_close hz
  have hs : |(z k:ℝ) - x k| ≤ 1 := by exact_mod_cast he k
  have hu := abs_le.mp hs
  have hv := abs_le.mp (h x hx k)
  have hf : |(z k:ℝ)| ≤ B := abs_le.mpr ⟨by linarith,by linarith⟩
  exact_mod_cast hf

private theorem ordered {A E : Finset Sweep.Site} {δ r : ℝ} {R : ℕ} {j : Fin 2}
    (h : ∀ x ∈ A, ∀ y ∈ E, δ*r ≤ (y j:ℝ) - x j)
    (hg : 8*(R:ℝ)+2 ≤ δ*r) (d e : ℕ) :
    ∀ z ∈ incidentSites (block d A), ∀ w ∈ incidentSites (block e E),
      8*(R:ℤ) ≤ w j - z j := by
  intro z hz w hw
  obtain ⟨x,hx,he⟩ := block_close hz
  obtain ⟨y,hy,hf⟩ := block_close hw
  have hs : |(z j:ℝ) - x j| ≤ 1 := by exact_mod_cast he j
  have ht : |(w j:ℝ) - y j| ≤ 1 := by exact_mod_cast hf j
  have hh : 8*(R:ℝ) ≤ (w j:ℝ) - z j := by
    linarith only [hg,h x hx y hy,(abs_le.mp hs).2,(abs_le.mp ht).1]
  exact_mod_cast hh

/-- The fixed finite angular experiment gives the infinite-plane bound
for arbitrary finite digit depth at one physical scale. -/
private theorem Estimate.gap (h : Estimate) (hν : IsFreeBoundaryState betaChi ν) : GapEstimate hν := by
  intro C K δ j σ hC hK hδ hσ
  obtain ⟨t,ht,hfit⟩ := h.scales hC hδ
  refine ⟨t,ht,?_⟩
  filter_upwards [hfit] with κ hκ
  filter_upwards [hκ] with r hr A E hA hE hg T S hT hS odd
  obtain ⟨B,R,L,hR,hm,hL,hB,hgap,hwidth,hpad,hlocal⟩ := hr
  obtain ⟨d,X,hX,rfl⟩ := hT
  obtain ⟨e,Y,hY,rfl⟩ := hS
  have hp : ∃ a, Facing j L R a (block d A) (block e E) := by
    rcases hσ with rfl | rfl
    · have hun : ∀ x ∈ A, ∀ y ∈ E, δ*r ≤ (y j:ℝ) - x j := by
        simpa only [one_mul] using hg
      obtain ⟨a,ha⟩ := exists_placement j (bounded hA hB d) (bounded hE hB e)
        (ordered hun hgap d e) hwidth
      exact ⟨a,.inl ha⟩
    · have hun : ∀ y ∈ E, ∀ x ∈ A, δ*r ≤ (x j:ℝ) - y j := by
        intro y hy x hx
        simpa only [neg_one_mul, neg_sub] using hg x hx y hy
      obtain ⟨a,ha⟩ := exists_placement j (bounded hE hB e) (bounded hA hB d)
        (ordered hun hgap e d) hwidth
      exact ⟨a,.inr ha⟩
  obtain ⟨a,ha⟩ := hp
  exact hlocal.displaced_le hν hR hm hL hpad ha hK X Y hX hY odd

theorem Estimate.strip {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (h : Estimate) (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop) :
    StripTest hν hW ht :=
  strip_of_estimate hν hW ht (h.gap hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band
end

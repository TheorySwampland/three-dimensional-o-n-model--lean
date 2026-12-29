module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Finite
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Invariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Select an actual common lattice placement with a strict
information lower bound through both finite-volume limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter MeasureTheory StatisticalMechanics Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open UniqueCFT.Geometry.Pulse (lineBox)
open NonGaussian (betaChi)
open Plane (entropy)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)

open scoped Topology

private theorem pick (S : Finset Sweep.Site → ℝ) (hs : TranslationInvariant S) (he : S ∅ = 0)
    {N : ℝ} (hn : 0 < N) (D θ : ℝ) :
    ∃ ω : Circle × ℂ, ω.2 ∈ cell ∧ inner S N D θ - 1/4 <
      sampleInfo S (magnify N (innerUpper D θ)) (magnify N (innerLower D θ)) ω := by
  obtain ⟨hi,hm⟩ := average_inner S hs he hn D θ
  by_contra! h
  have hw := integral_mono_ae hi (integrable_const (μ := Sweep.law) (inner S N D θ - 1/4))
    (ae_mem_cell.mono fun ω hω => h ω hω)
  rw [hm, integral_const, probReal_univ, one_smul] at hw
  linarith only [hw]

private theorem inner_disjoint {D θ N : ℝ} (hn : 0 < N)
    (hD : 16 ≤ D) (hθ : θ ∈ Ioc (0:ℝ) (1/8)) :
    Disjoint (magnify N (innerUpper D θ)) (magnify N (innerLower D θ)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,h⟩
  have he : b = a := by
    simpa only [inv_smul_smul₀ hn.ne'] using congrArg (fun z : ℂ => N⁻¹ • z) h
  subst b
  have hu := (upper_inside hD hθ (subset_closure ha) :
    a ∈ lineBox 0 (-D) (D^2) D).2.2.2
  have hl := (lower_inside hD hθ (subset_closure hb) :
    a ∈ lineBox 0 2 (D^2) D).2.2.1
  linarith only [hu,hl]

theorem sampled_lower {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (t : ℕ → ℝ) {D θ y : ℝ}
    (hD : 16 ≤ D) (hθ : θ ∈ Ioc (0:ℝ) (1/8))
    (h : ∀ᶠ i in l, y + 1 ≤ inner (entropy ν) (exp (t i)) D θ) :
    ∃ ω : ℕ → Circle × ℂ, (∀ i, (ω i).2 ∈ cell) ∧
      ∀ᶠ j in Light.mesh l, y + 1/2 <
        (test t ω (innerUpper D θ)).cost (test t ω (innerLower D θ)) j := by
  have hs := Plane.strip hν
  choose ω hω hsample using fun i =>
    pick (entropy ν) hs.translate hs.empty (exp_pos (t i)) D θ
  refine ⟨ω,hω,Light.eventually_mesh.mpr ?_⟩
  filter_upwards [h] with i hi
  let A := test t ω (innerUpper D θ)
  let B := test t ω (innerLower D θ)
  have hd : ∀ n, Disjoint (A i n) (B i n) := fun _ =>
    sites_disjoint ((upper_window D θ).magnify (exp_pos _))
      ((lower_window D θ).magnify (exp_pos _)) (inner_disjoint (exp_pos _) hD hθ) (ω i)
  have hlim := (Plane.box hν).tendsto_info (A i 0) (B i 0)
  have hlt : y + 1/2 < cmi (entropy ν) (A i 0) ∅ (B i 0) := by
    change y + 1/2 < sampleInfo (entropy ν) _ _ (ω i)
    linarith only [hi,hsample i]
  filter_upwards [hlim.eventually_const_lt hlt, Plane.Limit.eventually_layer (A i 0),
    Plane.Limit.eventually_layer (B i 0)] with n hn ha hb
  exact (Light.Patch.limit i n (hd n) ha hb).eventually_const_lt hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end

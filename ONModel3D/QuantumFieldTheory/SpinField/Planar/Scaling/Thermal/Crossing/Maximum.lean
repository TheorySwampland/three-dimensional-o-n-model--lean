module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Maximum.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Homogeneous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Stationary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! It suffices to construct the radial projections and measure
the thermal line on fixed, interacting laws. On all remaining
interacting laws only the homogeneity of the separated magnetic
kernel needs to be checked, with no exponent range as input. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Critical.Interaction Filter NonGaussian
open Crossing (Spectrum Homogeneous)

/-- The lattice test may depend on the sequence realizing the law.
The strict magnetic lower bound is available before the radial space
or the thermal comparison is chosen. -/
def FixedProjection (ν : State) {S : LatticeFamily} (hS : IsRawField S) (f : RealTest) : Prop :=
  ∀ (u : ℕ → ℕ) (hup : ∀ i, 0 < u i) (Q : FieldLaw 2), StrictMono u →
    HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q →
    HasNonGaussianMarginal Q → ∀ Δ : ℝ, Scales Q Δ → 1/2 < Δ →
      ∃ (μ : Spectrum) (v : ℕ → ℕ) (L : Line Q), StrictMono v ∧
        Nonempty (Projected Q Δ μ) ∧ L.Dominates μ ∧ L.Visible μ ∧
        Estimate ν hS f (u := u ∘ v) (fun i => hup (v i)) L

namespace FixedProjection

variable {ν : State} {S : LatticeFamily} {hS : IsRawField S} {f : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ}

theorem upper (h : FixedProjection ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hng : HasNonGaussianMarginal Q)
    (hs : Scales Q Δ) : Δ ≤ 3/4 := by
  obtain ⟨w,hw,hg,hl⟩ := Equator.Law.reciprocal_cluster hν hS hf hQ
  obtain ⟨k,hk,hu⟩ := strictMono_subseq_of_tendsto_atTop hg
  have ha := vanishing_reciprocal hu (fun i => hw (k i))
  have hc := Selection.probe_limit_of_tendsto hν hS hf ha (hl.comp hk.tendsto_atTop)
  have hd := Crossing.Coulomb.dimension hν hS hf hQ hng hs
  obtain ⟨_,_,_,_,⟨d⟩,_⟩ := h _ _ _ hu hc hng Δ hs hd
  exact d.upper

theorem recovers (h : FixedProjection ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (ht : Current.BoundedTwist)
    (hh : ∀ P ∈ clusterLaws ν S f, HasNonGaussianMarginal P → ∃ d : ℝ, Homogeneous P d) :
    Recovers ν hS f := by
  intro u hup Q hu hc
  have hQ : Q ∈ clusterLaws ν S f := ⟨_,vanishing_reciprocal hu hup,hc.1⟩
  obtain ⟨hng,Δ,_,hs⟩ := Crossing.interacting_of_fixed_bound hν hS hf ht hh
    (fun _ hP hn _ hs => (h.upper hν hf hP hn hs).trans_lt (by norm_num)) hQ
  have hd := Crossing.Coulomb.dimension hν hS hf hQ hng hs
  obtain ⟨μ,v,L,hv,⟨d⟩,hu',hl,he⟩ := h u hup Q hu hc hng Δ hs hd
  exact ⟨v,L,Δ,μ,hv,⟨d.toRadial hν hS hf hQ hs⟩,hu',hl,he⟩

end FixedProjection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

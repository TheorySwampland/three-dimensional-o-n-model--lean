module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Color.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Exchange

/-! For neutral input and output the two diagonal color
readings coincide. Exchange the inserted labels and reindex
the incoming tensor by the same permutation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

open NonGaussian (betaChi)
open Thermal.Crossing (Spectrum)
open Thermal.Dose.Leg.Insert (neutral swap_read)
open Thermal.Dose.Neutral.Fourier (charge)

variable {Q : FieldLaw 2} {μ : Spectrum} {Δ s : ℝ}
    {ν : Collision.State} {S : LatticeFamily} {f : RealTest}

private theorem swap_word {p : Location} (h : Place s (two p)) (a : Sheet) (l : Spin.Color a.n) :
    Spin.recolor (pairWord h a 1 l) (Equiv.swap 1 0 ∘ (pairWord h a 1 l).label) =
      pairWord h a 0 (Equiv.swap 1 0 ∘ l) := by
  have he : Equiv.swap (1 : Fin 2) 0 ∘ Fin.append ![1,1] l =
      Fin.append ![0,0] (Equiv.swap (1 : Fin 2) 0 ∘ l) := by
    funext j
    cases j using Fin.addCases with
    | left j => fin_cases j <;> rfl
    | right j => simp
  change Spin.recolor (pairWord h a 1 l) (Equiv.swap 1 0 ∘ Fin.append ![1,1] l) = _
  erw [he]
  rfl

theorem pair_swap (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (r : Thermal.Bond.Radial Q Δ μ)
    (g : Geometry r.K Δ) {x : Magnetic r.K Δ} (hx : x ∈ neutral r.K Δ)
    {p : Location} (h : Place s (two p)) (a : Sheet) (ha : charge a.q = 0) :
    ⟪x,pairBasis r.K Δ h a 1⟫_ℝ = ⟪x,pairBasis r.K Δ h a 0⟫_ℝ := by
  let V := pairBasis r.K Δ h a
  have hs : neutral r.K Δ ≤ (ℝ ∙ (V 1 - V 0))ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨b,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [inner_sub_right,sub_eq_zero]
    let e := Equiv.swap (1 : Fin 2) 0
    let E : Equiv.Perm (Spin.Color a.n) := Equiv.arrowCongr (Equiv.refl _) e
    simp only [V,pairBasis,inner_sum]
    conv_rhs => rw [← Equiv.sum_comp E]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hc : (product a.q l).re = (product a.q (E l)).re :=
      Thermal.Dose.Leg.Insert.exchange (invariant ha) l e
    have hb := swap_read hν hS hf hQ r g (Equiv.swap 1 0) b (pairWord h a 1 l)
    rw [swap_word] at hb
    rw [real_inner_smul_right,real_inner_smul_right,hc,basis,basis,
      real_inner_smul_right,real_inner_smul_right,hb]
    rfl
  exact sub_eq_zero.mp ((inner_sub_right ..).symm.trans
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hs hx)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end

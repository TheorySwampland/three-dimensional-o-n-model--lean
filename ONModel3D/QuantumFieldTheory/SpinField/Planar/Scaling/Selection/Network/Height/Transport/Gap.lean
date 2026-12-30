module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Move
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Band

/-! A single physical spectrum gives the gap above three for every
realization of one law. The eigenspace at three may be nontrivial.
No assumption is made on the multiplicity of its magnetic part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Equator.Peak.Wall.Width.Intrinsic
open Equator.Rigid.Special.Axis.Dilation (Space Speed core forward unit along_apply)
open Thermal.Dose.Transport.Physical (inversion scaling disk_standard radial radial_apply unitRadial unit_mem)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (Motion Translation Point ofSpaceTime)
open UniqueCFT.Entropy.Planar (represent)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Entropy.Pressure (heat)
open UniqueCFT.Diamond.Domain (vertical)

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {G : Ground H} {G' : Ground K} {T : Translation H} {T' : Translation K}
    {R : ℝ → Motion H} {R' : ℝ → Motion K} {U : H ≃ₗᵢ[ℂ] K}

open Filter Selection.Threshold
open scoped Topology InnerProductSpace

/-- The full operator has no energy strictly between three and q. -/
def Gap (A : H →L[ℂ] H) (q : ℝ) : Prop :=
  ∀ d : ℝ, 3 < d → ∀ x : H, x ≠ 0 → A x = Real.exp (-d) • x → q ≤ d

theorem exists_gap (A : H →L[ℂ] H) (hA : A.adjoint = A) (hc : IsCompactOperator A) :
    ∃ q > (3:ℝ), Gap A q := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let B := A.restrictScalars ℝ
  have hs : B.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪A x,y⟫_ℝ = ⟪x,A y⟫_ℝ
    rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,← A.adjoint_inner_right,hA]
  let E := {d : ℝ | d ∈ Set.Ioc (3:ℝ) 4 ∧ level B d ≠ ⊥}
  have hf : E.Finite :=
    (Thermal.Dose.Transport.Physical.occupied_finite hs hc 4).subset
      (fun _ h => ⟨h.1.2,h.2⟩)
  have he : ∀ᶠ q in 𝓝[>] (3:ℝ), ∀ d ∈ E, q ≤ d :=
    (hf.eventually_all).mpr fun d hd =>
      (eventually_le_nhds hd.1.1).filter_mono nhdsWithin_le_nhds
  have h₁ : ∀ᶠ q in 𝓝[>] (3:ℝ), 3 < q := self_mem_nhdsWithin
  have h₂ : ∀ᶠ q in 𝓝[>] (3:ℝ), q ≤ 4 :=
    (eventually_le_nhds (by norm_num : (3:ℝ) < 4)).filter_mono nhdsWithin_le_nhds
  obtain ⟨q,hq,hq₁,hq₂⟩ := (he.and (h₁.and h₂)).exists
  refine ⟨q,hq₁,fun d hd x hx hAx => ?_⟩
  rcases le_total d 4 with hle | hle
  · exact hq d ⟨⟨hd,hle⟩,(Submodule.ne_bot_iff _).mpr
      ⟨x,Module.End.mem_eigenspace_iff.mpr hAx,hx⟩⟩
  · exact hq₂.trans hle

omit [CompleteSpace H] [CompleteSpace K] in
theorem Gap.transfer {A : H →L[ℂ] H} {B : K →L[ℂ] K} {q : ℝ} (hg : Gap B q)
    (V : H ≃ₗᵢ[ℂ] K) (hv : ∀ x, V (A x) = B (V x)) : Gap A q := by
  intro d hd x hx he
  refine hg d hd (V x) (fun h => hx (V.injective (h.trans (map_zero V).symm))) ?_
  rw [← hv,he,← Complex.coe_smul,← Complex.coe_smul,map_smul]

def CommonGap (μ : FieldLaw 2) (q : ℝ) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : Ground E} {W : Translation E} {V : ℝ → Motion E}, Grid μ P →
    ∀ (s : Space P W V) (a : Speed P W),
      Gap (unitRadial (inversion a) (scaling a) (heat s.clock)) q

theorem common_gap {μ : FieldLaw 2} (hg : Grid μ G) (s : Space G T R) (a : Speed G T)
    (hA : (unitRadial (inversion a) (scaling a) (heat s.clock)).adjoint =
      unitRadial (inversion a) (scaling a) (heat s.clock))
    (hc : IsCompactOperator (unitRadial (inversion a) (scaling a) (heat s.clock))) :
    ∃ q > (3:ℝ), CommonGap μ q := by
  obtain ⟨q,hq,h⟩ := exists_gap _ hA hc
  refine ⟨q,hq,?_⟩
  intro E _ _ _ P W V hp v b
  obtain ⟨U,hu⟩ := transferred hp hg v s b a
  exact h.transfer U hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
end

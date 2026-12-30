module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright.Generate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Side
import UniqueCFT.Entropy.WordVector
import UniqueCFT.Entropy.Planar.Net
import Mathlib.Algebra.Star.Subalgebra

/-! Cone-preserving operators suffice for the quarter modular test. Their
linear span approximates the vacuum graph in both coordinates. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy.PulseWord.Algebra
open Quarter Filter
open scoped Topology InnerProductSpace Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M R : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {N : Set ℂ → VonNeumannAlgebra H} {X Y : Set ℂ}

theorem adjoint_keeps (B : Board N R P X Y) {A : H →L[ℂ] H}
    (ha : ∀ x ∈ P, A x ∈ P) : ∀ x ∈ P, star A x ∈ P := by
  refine B.flat_keeps.mp ?_
  rw [ContinuousLinearMap.star_eq_adjoint,← B.flat_adjoint]
  exact (B.flat_keeps.mpr ha).adjoint

private def positiveMaps (M : VonNeumannAlgebra H) (P : Set H) : Submonoid (H →L[ℂ] H) where
  carrier := {A | A ∈ M ∧ ∀ x ∈ P, A x ∈ P}
  one_mem' := ⟨one_mem _,fun _ hx => hx⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1,fun x hx => ha.2 _ (hb.2 x hx)⟩

private theorem maps_closed (B : Board N R P X Y) :
    star (positiveMaps M P : Set (H →L[ℂ] H)) ⊆ positiveMaps M P := by
  intro A hA
  have h : star A ∈ positiveMaps M P := hA
  rw [← star_star A]
  exact ⟨star_mem h.1,adjoint_keeps B h.2⟩

private theorem Generates.approx (h : Generates M P) (B : Board N R P X Y)
    {A : H →L[ℂ] H} (ha : A ∈ M) (Ω : H) :
    (A Ω,star A Ω) ∈ closure {p : H × H | ∃ T ∈ Submodule.span ℂ (positiveMaps M P : Set (H →L[ℂ] H)),
      p = (T Ω,star T Ω)} := by
  let S := StarAlgebra.adjoin ℂ (positiveMaps M P : Set (H →L[ℂ] H))
  have hm := h (UniqueCFT.Entropy.Planar.dual (S : Set _)).commutant (fun C hc hp =>
    VonNeumannAlgebra.mem_commutant_iff.mpr fun _ hy =>
      (UniqueCFT.Entropy.Planar.mem_dual.mp hy C (.inl
        (StarAlgebra.subset_adjoin ℂ (positiveMaps M P : Set (H →L[ℂ] H)) (show C ∈ positiveMaps M P from ⟨hc,hp⟩)))).symm)
  have hi : A ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer := by
    intro T hT
    have ht : T ∈ UniqueCFT.Entropy.Planar.dual (S : Set _) := by
      refine UniqueCFT.Entropy.Planar.mem_dual.mpr fun Z hz => hT Z ?_
      rcases hz with hz|hz
      · exact hz
      · have hz' : star Z ∈ S := hz
        change Z ∈ S
        simpa only [star_star] using star_mem hz'
    exact VonNeumannAlgebra.mem_commutant_iff.mp (hm ha) T ht
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨C,hC,hnear⟩ := Amplification.exists_close hi (fun _ : Unit => Ω) hε
  refine ⟨_,⟨C,?_,rfl⟩,?_⟩
  · change C ∈ (StarAlgebra.adjoin ℂ (positiveMaps M P : Set (H →L[ℂ] H))).toSubalgebra.toSubmodule at hC
    rwa [StarAlgebra.adjoin_eq_span,Set.union_eq_left.mpr (maps_closed B),(positiveMaps M P).closure_eq] at hC
  · rw [Prod.dist_eq]
    exact max_lt (hnear ()).1 (hnear ()).2

theorem Generates.mid_total (h : Generates M P) (B : Board N R P X Y) (k : StandardAt M Ω)
    {b : H} (hb : ∀ A ∈ M, (∀ x ∈ P, A x ∈ P) → ⟪b,atMid (standard k.1 k.2) (A Ω)⟫_ℂ = 0) :
    b = 0 := by
  let D := standard k.1 k.2
  have hl : Submodule.span ℂ (positiveMaps M P : Set (H →L[ℂ] H)) ≤
      M.toStarSubalgebra.toSubalgebra.toSubmodule :=
    Submodule.span_le.mpr fun _ hA => hA.1
  have hz (A : H →L[ℂ] H) (ha : A ∈ Submodule.span ℂ (positiveMaps M P : Set (H →L[ℂ] H))) :
      ⟪b,atMid D (A Ω)⟫_ℂ = 0 := by
    induction ha using Submodule.span_induction with
    | mem T hT => exact hb T hT.1 hT.2
    | zero =>
      have he := mid_smul (local_graph k.1 k.2 (one_mem M)) 0
      rw [zero_smul,zero_smul] at he
      rw [zero_apply,he,inner_zero_right]
    | add A B ha hb ia ib =>
      rw [add_apply,mid_add (local_graph k.1 k.2 (hl ha)) (local_graph k.1 k.2 (hl hb)),
        inner_add_right,ia,ib,add_zero]
    | smul c T ht ih =>
      rw [smul_apply,mid_smul (local_graph k.1 k.2 (hl ht)),inner_smul_right,ih,mul_zero]
  refine mid_local_total k fun A ha => ?_
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp (h.approx B ha Ω)
  choose T hT he using hf
  have h₁ : Tendsto (fun n => T n Ω) atTop (𝓝 (A Ω)) :=
    ht.fst_nhds.congr fun n => congrArg Prod.fst (he n)
  have h₂ : Tendsto (fun n => star (T n) Ω) atTop (𝓝 (star A Ω)) :=
    ht.snd_nhds.congr fun n => congrArg Prod.snd (he n)
  have ht' := mid_tendsto (fun n => local_graph k.1 k.2 (hl (hT n))) (local_graph k.1 k.2 ha) h₁ h₂
  exact tendsto_nhds_unique (((innerSL ℂ b).continuous.tendsto _).comp ht')
    (tendsto_const_nhds.congr fun i => (hz _ (hT i)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright
end

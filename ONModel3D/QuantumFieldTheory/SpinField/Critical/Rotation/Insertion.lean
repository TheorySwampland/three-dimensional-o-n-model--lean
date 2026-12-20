module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.AngularGrowth
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.TimeGrowth
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.TimeTail
public import NonzeroQFT.InsertionSubspace

/-! One self-adjoint operator at each component and spacing, used
simultaneously on all mixed initial words. The time and angular cutoff
estimates are properties of these same operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open scoped InnerProductSpace

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {i : Fin 3}
  {h : Reflected M (coordinateFieldMirror i)} {k l : ℕ}
  {x : Config 2 k} {y : Config 2 l} {t : ℝ}

open NonzeroQFT
variable {μ : FieldLaw N} {V : PointFamily h K}

/-- The operator and all its point-word iterates, without choosing an
extension separately for each starting vector. -/
structure Insertion (V : PointFamily h K) where
  operator : Fin N → (t : ℝ) → 0 < t → h.gram.Space →ₗ.[ℂ] h.gram.Space
  selfAdjoint : ∀ j t ht, IsSelfAdjoint (operator j t ht)
  acts : ∀ j t ht (u : Start N i) (n : ℕ),
    (V.chain j t u n,V.chain j t u (n+1)) ∈ (operator j t ht).graph

theorem PointFamily.exists_insertion (V : PointFamily h K) (hd : ChartDensity M K)
    (hm : RepresentsMoments μ M) (hg : JointInsertionChainBound μ) :
    Nonempty (Insertion V) := by
  obtain ⟨C,D,_,hg⟩ := V.angular_growth hd hm hg
  have hA (j : Fin N) (t : ℝ) (ht : 0 < t) :
      ∃ A : h.gram.Space →ₗ.[ℂ] h.gram.Space, IsSelfAdjoint A ∧
        ∀ u n, (V.chain j t u n,V.chain j t u (n+1)) ∈ A.graph := by
    obtain ⟨B,hB,_,hb⟩ := hg t ht
    obtain ⟨A,ha,hact,_⟩ := exists_selfAdjoint_insertion_on_orbit_span (V.chain j t)
      (V.chain_symmetric hd j ht) (fun u => by
        obtain ⟨r,hr,hu,hp⟩ := u.positive.clearance
        exact ⟨D u.length r,B,u.length,zero_le_one.trans hB,hb j u r hr hu hp⟩)
    exact ⟨A,ha,hact⟩
  choose A ha hact using hA
  exact ⟨⟨A,ha,hact⟩⟩

namespace Insertion

variable (A : Insertion V)

/-- Values at nonpositive spacing are unused. -/
def cutoff (j : Fin N) (t R : ℝ) : h.gram.Space →L[ℂ] h.gram.Space :=
  if ht : 0 < t then insertionSpectralCutoff (A.selfAdjoint j t ht) R else 0

theorem cutoff_eq (j : Fin N) (ht : 0 < t) (R : ℝ) :
    A.cutoff j t R = insertionSpectralCutoff (A.selfAdjoint j t ht) R :=
  dite_eq_left ht

theorem norm_cutoff (j : Fin N) (t R : ℝ) (ht : 0 < t) (hR : 0 ≤ R) :
    ‖A.cutoff j t R‖ ≤ R := by
  rw [A.cutoff_eq j ht]
  exact norm_insertionSpectralCutoff_le _ hR

theorem cutoff_selfAdjoint (j : Fin N) (t R : ℝ) (ht : 0 < t) (hR : 0 ≤ R) :
    IsSelfAdjoint (A.cutoff j t R) := by
  rw [A.cutoff_eq j ht]
  exact insertionSpectralCutoff_isSelfAdjoint _ hR

theorem time_estimate (hd : ChartDensity M K) (hm : RepresentsMoments μ M)
    (hg : JointGapBound μ) :
    ∃ T : TimeCutoff V, T.op = A.cutoff := by
  obtain ⟨C,hC,hbound⟩ := V.time_growth hd hm hg
  refine ⟨⟨C,Real.log 2/2,16384,fun t => C * (1+t⁻¹^3),hC,
    half_pos (Real.log_pos (by norm_num)),by norm_num,fun _ => rfl,
    A.cutoff,A.norm_cutoff,A.cutoff_selfAdjoint,?_⟩,rfl⟩
  intro k l j x t R ht hx hR hq
  let u : Start N i := ⟨k,l,x,hx.positive ht⟩
  have hc := zero_lt_one.trans_le hC
  have hB : 0 < C * (1+t⁻¹^3) := by positivity
  have he := time_cutoff_tail (A.selfAdjoint j t ht) (V.chain j t u)
    (A.acts j t ht u) k hB hR hq (hbound t ht j u hx)
  rw [V.chain_zero,V.chain_one] at he
  rw [A.cutoff_eq j ht]
  exact he

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end

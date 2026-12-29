module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Tables read on the lattice. At sites which converge to separate points
the expectations converge to the separated correlations of the cluster
law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation MvPolynomial Critical NonGaussian MeasureTheory Filter
open Critical.Interaction (Kernel)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Equator.Rigid (axialUnit axialUnit_kernel normalizedKernel Growth)
open scoped Topology

namespace Table

variable {U : Set (Point 2)} {S T : Table} {z : ℝ} {π : Point 2 → Site}

/-- Read a table in one spin configuration at chosen lattice sites. -/
def sample (z : ℝ) (π : Point 2 → Site) (T : Table) : Observable :=
  fun σ => eval (fun v => z * (σ (π v.2)).val v.1) T

theorem sample_add (S T : Table) : sample z π (S+T) = sample z π S + sample z π T :=
  funext fun _ => map_add _ S T

theorem sample_mul (S T : Table) : sample z π (S*T) = sample z π S * sample z π T :=
  funext fun _ => map_mul _ S T

theorem sample_smul (a : ℝ) (T : Table) : sample z π (a • T) = a • sample z π T :=
  funext fun _ => by rw [sample,smul_eq_C_mul,map_mul,eval_C]; rfl

theorem sample_zero : sample z π 0 = 0 := funext fun _ => map_zero _

theorem sample_word (s : Finset (Fin 2 × Point 2)) (σ : SpinConfiguration 2) :
    sample z π (word s) σ = ∏ v ∈ s, z * (σ (π v.2)).val v.1 := by
  rw [sample,word,map_prod]
  exact Finset.prod_congr rfl fun v _ => eval_X _

theorem sample_push (f : Point 2 → Point 2) (T : Table) :
    sample z π (push f (fun _ => 1) T) = sample z (π ∘ f) T := by
  funext σ
  have h : (eval fun v : Fin 2 × Point 2 => z * (σ (π v.2)).val v.1).comp
      (push f fun _ => 1 : Table →ₐ[ℝ] Table).toRingHom =
      eval fun v : Fin 2 × Point 2 => z * (σ (π (f v.2))).val v.1 := by
    refine ringHom_ext (fun a => ?_) fun v => ?_
    · have h : push f (fun _ => 1) (C a) = (C a : Table) := by rw [algHom_C]; rfl
      exact (congrArg _ h).trans ((eval_C a).trans (eval_C a).symm)
    · change eval _ (push f (fun _ => 1) (X v)) = _
      rw [push_X,map_mul,eval_C,eval_X,eval_X,one_mul]
  exact RingHom.congr_fun h T

theorem sample_comp (ρ : Site → Site) (T : Table) (σ : SpinConfiguration 2) :
    sample z π T (σ ∘ ρ) = sample z (ρ ∘ π) T σ := rfl

theorem sample_bounded (z : ℝ) (π : Point 2 → Site) (T : Table) :
    IsBoundedObservable (sample z π T) := by
  refine .of_continuous ?_
  induction T using MvPolynomial.induction_on with
  | C a =>
    have h : sample z π (C a) = fun _ => a := funext fun _ => eval_C a
    rw [h]
    exact continuous_const
  | add S T hS hT =>
    rw [sample_add]
    exact hS.add hT
  | mul_X T v hT =>
    rw [sample_mul]
    refine hT.mul ?_
    have h : sample z π (X v) = fun σ => z * (σ (π v.2)).val v.1 := funext fun _ => eval_X v
    rw [h]
    exact continuous_const.mul ((EuclideanSpace.proj v.1).continuous.comp
      (continuous_apply (π v.2)).subtypeVal)

theorem sample_depends {B : Set Site} (hT : T ∈ Clean U) (hπ : ∀ x ∈ U, π x ∈ B) :
    DependsOn (sample z π T) B := by
  intro σ τ h
  refine clean_induction (p := fun T => sample z π T σ = sample z π T τ) hT (fun s hs _ => ?_)
    (by rw [sample_zero]; rfl) (fun _ _ h₁ h₂ => by
      rw [sample_add]; exact congrArg₂ (·+·) h₁ h₂)
    (fun a _ h => by rw [sample_smul]; exact congrArg (a * ·) h)
  rw [sample_word,sample_word]
  exact Finset.prod_congr rfl fun v hv => by rw [h _ (hπ _ (hs v hv))]

/-- The chosen sites converge to the points of a set. -/
def Tracks (a : ℕ → Spacing) (π : ℕ → Point 2 → Site) (U : Set (Point 2)) : Prop :=
  ∀ x ∈ U, Tendsto (fun i => position (a i) (π i x)) atTop (𝓝 x)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {a : ℕ → Spacing} {ϖ : ℕ → Point 2 → Site}

theorem sample_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν F (probeUnit ν F p) (a i)) atTop (𝓝 Q))
    (hT : T ∈ Clean U) (hπ : Tracks a ϖ U) :
    Tendsto (fun i => ∫ σ, sample (axialUnit hν (a i)).val (ϖ i) T σ ∂ν.toMeasure) atTop
      (𝓝 (value (normalizedKernel Q) T)) := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hQ : Q ∈ clusterLaws ν F p := ⟨a,ha,hl⟩
  have hi (i) (T : Table) : Integrable (sample (axialUnit hν (a i)).val (ϖ i) T) ν.toMeasure :=
    (sample_bounded _ _ T).integrable ν
  refine clean_induction (p := fun T => Tendsto (fun i => ∫ σ,
    sample (axialUnit hν (a i)).val (ϖ i) T σ ∂ν.toMeasure) atTop
      (𝓝 (value (normalizedKernel Q) T))) hT (fun s hs hj => ?_) ?_ (fun S T h₁ h₂ => ?_)
      (fun c T h => ?_)
  · have hx : Function.Injective fun i => (s.equivFin.symm i).val.2 := fun i j he =>
      s.equivFin.symm.injective (Subtype.ext (hj (s.equivFin.symm i).property
        (s.equivFin.symm j).property he))
    have ht := axialUnit_kernel hν hS hp ha hl (hg.unit hν hS hp hQ)
      (fun i => (s.equivFin.symm i).val.1) hx
      (x := fun j i => ϖ j (s.equivFin.symm i).val.2)
      (tendsto_pi_nhds.mpr fun i => hπ _ (hs _ (s.equivFin.symm i).property))
    rw [value_word]
    refine ht.congr fun j => ?_
    change _ * (∫ σ, ∏ i, (σ (ϖ j (s.equivFin.symm i).val.2)).val (s.equivFin.symm i).val.1
      ∂ν.toMeasure) = _
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    rw [sample_word,Finset.prod_mul_distrib,Finset.prod_const,← Finset.prod_attach]
    exact congrArg (_ * ·) (Equiv.prod_comp s.equivFin.symm
      (fun v : s => (σ (ϖ j v.val.2)).val v.val.1))
  · simp only [sample_zero,map_zero,Pi.zero_apply,integral_zero]
    exact tendsto_const_nhds
  · rw [map_add]
    refine (h₁.add h₂).congr fun i => ?_
    rw [sample_add]
    exact (integral_add (hi i S) (hi i T)).symm
  · rw [map_smul]
    refine (h.const_mul c).congr fun i => ?_
    rw [sample_smul]
    exact (integral_const_mul c _).symm

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end

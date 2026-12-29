module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Origin.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Encoding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Lattice
import Mathlib.Tactic.Positivity

/-! All legs use one site set large enough for their compact tests.
The sign on a magnetic leg changes only its evaluation charge. The
positive lattice weights carry both the cell volume and the raw unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Collision StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal.Infrared.Replica (Word cosine)
open scoped ComplexConjugate

variable {S : LatticeFamily} {m : ℕ}

private theorem letter (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (q : Bool) (g : RealTest) (Ω : Finset Site)
    (hΩ : ∀ x ∉ Ω, g (OrderedPhase.samplePoint (inverseMesh a) x) = 0)
    (σ : SpinConfiguration 2) :
    (if q then magnetic ((z a).val • S a σ) g else conj (magnetic ((z a).val • S a σ) g)) =
      ∑ x : Ω, ((a.val^3 * (z a).val * g (OrderedPhase.samplePoint (inverseMesh a) x) : ℝ) : ℂ) *
        (((if q then XY.evaluation (x:Site) else (XY.evaluation (x:Site))⁻¹)
           (fun y => XY.point (σ y))) : ℂ) := by
  have he := DFunLike.congr_fun (Removal.sample_sum hS z a g Ω hΩ) σ
  rw [ContinuousMap.sum_apply,← Finset.sum_attach,Finset.attach_eq_univ] at he
  change magnetic ((z a).val • S a σ) g = _ at he
  rw [he]
  cases q with
  | true =>
    simp only [ite_true,ContinuousMap.smul_apply,Complex.real_smul]
    rfl
  | false =>
    simp only [Bool.false_eq_true,ite_false,ContinuousMap.smul_apply,Complex.real_smul,
      map_sum,map_mul,Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun x _ => congrArg (_ * ·) ?_
    exact (Circle.coe_inv_eq_conj (XY.point (σ x))).symm

private theorem charged (q : Fin m → Word) (z : Site → Circle) :
    ((∏ i, q i) z : ℂ) = ∏ i, (q i z : ℂ) := by
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,ContinuousMonoidHom.mul_apply,Circle.coe_mul,ih]

theorem on_window (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (q : Fin m → Bool) (g : Fin m → RealTest) (Ω : Finset Site)
    (hΩ : ∀ i, ∀ x ∉ Ω, g i (OrderedPhase.samplePoint (inverseMesh a) x) = 0)
    (σ : SpinConfiguration 2) :
    (∏ i, if q i then magnetic ((z a).val • S a σ) (g i)
      else conj (magnetic ((z a).val • S a σ) (g i))).re =
      ∑ s : Fin m → Ω, (∏ i, a.val^3 * (z a).val *
        g i (OrderedPhase.samplePoint (inverseMesh a) (s i))) *
        cosine (∏ i, if q i then XY.evaluation (s i).val else (XY.evaluation (s i).val)⁻¹) σ := by
  simp_rw [fun i => letter hS z a (q i) (g i) Ω (hΩ i) σ]
  rw [Fintype.prod_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib,← Complex.ofReal_prod,Complex.re_ofReal_mul]
  exact congrArg (_ * ·) (congrArg Complex.re (charged _ _).symm)

theorem expansion (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (q : Fin m → Bool) (g : Fin m → RealTest) (hg : ∀ i, Window (g i)) :
    ∃ Ω : Finset Site, ∃ v : Fin m → Ω → ℝ, (∀ i x, 0 ≤ v i x) ∧
      ∀ σ, (∏ i, if q i then magnetic ((z a).val • S a σ) (g i)
        else conj (magnetic ((z a).val • S a σ) (g i))).re =
        ∑ s : Fin m → Ω, (∏ i, v i (s i)) *
          cosine (∏ i, if q i then XY.evaluation (s i).val else (XY.evaluation (s i).val)⁻¹) σ := by
  choose R hR using fun i => OrderedPhase.exists_sample_box (inverseMesh a) (g i) (hg i).1
  let Ω := Finset.univ.biUnion (fun i => box (R i))
  refine ⟨Ω,fun i x => a.val^3*(z a).val*g i (OrderedPhase.samplePoint (inverseMesh a) x),
    fun i _ => mul_nonneg (mul_nonneg (pow_nonneg a.property.le _) (z a).property.le) ((hg i).2 _),
    on_window hS z a q g Ω ?_⟩
  intro i x hx
  exact hR i x fun hy => hx (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hy⟩)

theorem table (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (q : Fin m → Bool) (g : Fin m → RealTest) (hg : ∀ i, Window (g i)) :
    ∃ B : Thermal.Infrared.Replica.Table, B.Positive ∧
      ∀ σ, (∏ i, if q i then magnetic ((z a).val • S a σ) (g i)
        else conj (magnetic ((z a).val • S a σ) (g i))).re =
        ∑ j, B.weight j * cosine (B.word j) σ := by
  obtain ⟨Ω,v,hv,he⟩ := expansion hS z a q g hg
  let p : (Fin m → Ω) → Word := fun s =>
    ∏ i, if q i then XY.evaluation (s i).val else (XY.evaluation (s i).val)⁻¹
  let u : (Fin m → Ω) → ℝ := fun s => ∏ i, v i (s i)
  refine ⟨Thermal.Infrared.Replica.toTable p u,
    Thermal.Infrared.Replica.toTable_positive p (fun _ => Finset.prod_nonneg fun _ _ => hv _ _),?_⟩
  intro σ
  exact (he σ).trans (Thermal.Infrared.Replica.toTable_read p u (fun r => cosine r σ)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end

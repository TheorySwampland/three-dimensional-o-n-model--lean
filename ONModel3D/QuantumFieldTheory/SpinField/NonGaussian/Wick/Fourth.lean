module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Density
import IsingI.WickFour
import Mathlib.Tactic.FinCases

/-! The connected fourth moment has an analytic density off the diagonals.
The two-point factors need only be integrated on disjoint supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick

open MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom
open Critical Critical.Reconstruction Critical.Vacuum
open IsingI.WickFour (pair integral_wick_mul)

variable {μ : FieldLaw 2} {S : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

private theorem pair_injective {i j : Fin 4} (hij : i < j) :
    Function.Injective (![i, j] : Fin 2 → Fin 4) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | exact (hij.ne h).elim | exact (hij.ne' h).elim

private def connected (D : Reduced 2) (c : Fin 2) (x : Config 2 4) : ℂ :=
  realSection D (fun _ => c) x -
    wickSum (fun i j => realSection D (fun _ => c) (pair x i j))

private theorem analytic_connected {D : Reduced 2} (h : Coherent D) (c : Fin 2) :
    AnalyticOnNhd ℝ (connected D c) {x | Function.Injective x} := by
  intro x hx
  have hp (i j : Fin 4) (hij : i < j) :
      AnalyticAt ℝ (fun y : Config 2 4 => realSection D (fun _ => c) (pair y i j)) x := by
    have hp' : Function.Injective (pair x i j) := hx.comp (pair_injective hij)
    apply (realSection_analytic h (fun _ => c) _ hp').comp (f := fun y => pair y i j)
    exact AnalyticAt.pi (f := fun a (y : Config 2 4) => y (![i, j] a)) fun a =>
      (ContinuousLinearMap.proj (![i, j] a) : Config 2 4 →L[ℝ] Point 2).analyticAt x
  exact (realSection_analytic h (fun _ => c) x hx).sub
    ((((hp 0 1 (by decide)).mul (hp 2 3 (by decide))).add
      ((hp 0 2 (by decide)).mul (hp 1 3 (by decide)))).add
      ((hp 0 3 (by decide)).mul (hp 1 2 (by decide))))

private theorem integral_connected {D : Reduced 2} (hm : RepresentsMoments μ S)
    (hos : IsOSMultiplet S) (he : D.OrderedRecovery S) (c : Fin 2)
    (f : Fin 4 → RealTest) (hc : ∀ i, HasCompactSupport ⇑(f i))
    (hd : Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) :
    (fourthCumulant μ (EuclideanSpace.single c 1) f : ℂ) =
      ∫ x, connected D c x * ∏ i, (f i (x i) : ℂ) := by
  let G := realSection D (k := 1) (fun _ => c)
  have h₄ := moment_integral_of_separated hm hos he (fun _ => c) f hc hd
  have h₂ (i j : Fin 4) (hij : i < j) :
      Integrable (fun y => G y * ((f i (y 0) : ℂ) * (f j (y 1) : ℂ))) ∧
      ((∫ ω, ω (componentTest c (f i)) * ω (componentTest c (f j)) ∂μ.toMeasure : ℝ) : ℂ) =
        ∫ y, G y * ((f i (y 0) : ℂ) * (f j (y 1) : ℂ)) := by
    have hp := moment_integral_of_separated hm hos he (fun _ => c) (pair f i j) (fun _ => hc _)
      (fun _ _ hab => hd ((pair_injective hij).ne hab))
    simpa only [mixedMoment, Nat.reduceAdd, Fin.prod_univ_two, pair, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hp
  have hwick := integral_wick_mul (fun _ _ => G)
    (fun i y => (f i y : ℂ)) (fun i j hij => (h₂ i j hij).1)
  simp only [connected, sub_mul]
  refine Eq.trans ?_ ((integral_sub h₄.1 hwick.1).trans
    (congrArg₂ (· - ·) h₄.2.symm hwick.2)).symm
  change (QFTModel.Ising3D.centeredFourthCumulant μ.toMeasure
    (fun i ω => ω (componentTest c (f i))) : ℂ) = _
  simp only [QFTModel.Ising3D.centeredFourthCumulant, QFTModel.Ising3D.wickSum, mixedMoment,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    (h₂ 0 1 (by decide)).2, (h₂ 2 3 (by decide)).2, (h₂ 0 2 (by decide)).2,
    (h₂ 1 3 (by decide)).2, (h₂ 0 3 (by decide)).2, (h₂ 1 2 (by decide)).2]

/-- The moment and all three pairings use the same Euclidean continuation.
The formula includes arbitrary orderings and allows signed compact tests. -/
theorem exists_fourth_density (hm : RepresentsMoments μ S)
    (hos : IsOSMultiplet S) (hw : IsJointWickPair S W) (hW : IsWightmanMultiplet W) (c : Fin 2) :
    ∃ K : Config 2 4 → ℂ, AnalyticOnNhd ℝ K {x | Function.Injective x} ∧
      ∀ f : Fin 4 → RealTest, (∀ i, HasCompactSupport ⇑(f i)) →
        (Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) →
        (fourthCumulant μ (EuclideanSpace.single c 1) f : ℂ) =
          ∫ x, K x * ∏ i, (f i (x i) : ℂ) := by
  obtain ⟨D, rfl⟩ := exists_reduced (N := 2) hW
  have he := D.ordered_of_wick hw
  exact ⟨connected D c, analytic_connected (coherent_of_ordered hos he) c,
    integral_connected hm hos he c⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick
end

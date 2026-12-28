module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Character
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Gibbs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! # Moving the polar projection across the lattice pairing -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Visitor
open Shell.Visitor (physical)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Construction.ContactGrid (spinWord spinWord_bounded)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}
variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

variable {X Y : Observable}

theorem polar_pairing (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (a : Fin 3) :
    pairing ν (polar a X) Y = ∑ s : Signs,
      sign s a * pairing ν X (fun σ => Y (σ ∘ lattice s)) := by
  have hi (s : Signs) := ((hX.reindex (lattice s)).mul hY).integrable ν
  simp only [pairing, polar, Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun s _ => (hi s).const_mul (sign s a))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_const_mul]
  exact congrArg (sign s a * ·)
    (integral_signedPermutation_mul (Threshold.reflected hν).1.cubic hX hY (Equiv.refl _) s)

theorem translate_flip (s : Signs) (u : Site) (σ : SpinConfiguration 2) :
    QFTInfra.LatticeMaximalCorrelation.translate u (σ ∘ lattice s) = QFTInfra.LatticeMaximalCorrelation.translate (lattice s u) σ ∘ lattice s := by
  funext v
  simp only [QFTInfra.LatticeMaximalCorrelation.translate,Function.comp_apply,lattice_add]

theorem polar_physical (hν : IsFreeBoundaryState betaChi ν) (hX : IsBoundedObservable X)
    (Δ B : ℝ) (z : Spacing → Spacing) (b : Spacing) (w : ℕ+) (a : Fin 3) (u : Site)
    (x : Point 2) :
    pairing ν (polar a X) (shift u (physical Δ B z b w (strain (pulse a) x))) =
      ∑ s : Signs, pairing ν X (shift (lattice s u)
        (physical Δ B z b w (strain (pulse a) (flip s x)))) := by
  have hY : IsBoundedObservable (shift u (physical Δ B z b w (strain (pulse a) x))) := (IsBoundedObservable.of_continuous
    (Shell.Visitor.physical_continuous Δ B z b w (strain (pulse a) x))).translate u
  rw [polar_pairing hν hX hY]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [pairing,shift,Function.comp_apply,translate_flip,physical_flip]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [mul_left_comm, ← mul_assoc (sign s a),sign_self,one_mul]

def fixedWord (Z : Local c n) (z : Spacing → Spacing) (l : Fin m → Fin 2)
    (y : Config 2 m) (j : ℕ) : Observable :=
  Z.X j * probe z (n j) l y

theorem fixedWord_bounded (Z : Local c n) (z : Spacing → Spacing) (l : Fin m → Fin 2)
    (y : Config 2 m) (j : ℕ) : IsBoundedObservable (fixedWord Z z l y j) :=
  (Z.bounded j).mul (spinWord_bounded ..)

theorem fixedWord_pairing (ν : ProbabilityMeasure (SpinConfiguration 2)) (Z : Local c n)
    (z : Spacing → Spacing) (Δ B : ℝ) (A : Tensor) (l : Fin m → Fin 2)
    (y : Config 2 m) (t : ℝ) (j : ℕ) (u : Site) :
    pairing ν (fixedWord Z z l y j) (shift u
      (physical Δ B z (mesh (n j)) (Shell.Visitor.width t (mesh (n j))) A)) =
    Compact.Active.pin ν Z z Δ B A l t j u (meshSite (n j - 1) ∘ y) := by
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [fixedWord,Pi.mul_apply,probe,Compact.read,Fin.prod_univ_one,Matrix.cons_val_zero,
    shift,Function.comp_apply]
  ring

theorem projected_pin (hν : IsFreeBoundaryState betaChi ν) (Z : Local c n)
    (z : Spacing → Spacing) (Δ B : ℝ) (l : Fin m → Fin 2) (y : Config 2 m)
    (a : Fin 3) (u : Site) (x : Point 2) (t : ℝ) (j : ℕ) :
    pairing ν (polar a (fixedWord Z z l y j)) (shift u
      (physical Δ B z (mesh (n j)) (Shell.Visitor.width t (mesh (n j))) (strain (pulse a) x))) =
    ∑ s : Signs, Compact.Active.pin ν Z z Δ B (strain (pulse a) (flip s x))
      l t j (lattice s u) (meshSite (n j - 1) ∘ y) := by
  rw [polar_physical hν (fixedWord_bounded ..)]
  exact Finset.sum_congr rfl fun s _ => fixedWord_pairing ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity
end

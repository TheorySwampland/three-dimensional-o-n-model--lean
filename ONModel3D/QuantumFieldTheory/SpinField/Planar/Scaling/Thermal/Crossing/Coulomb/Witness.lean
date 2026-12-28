module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Density
import IsingI.WickFour
import NonzeroQFT.AngularVolume

/-! The separated four-point deficit cannot vanish identically.
Integrate its three pairings against disjoint compact tests and
compare with the strict fourth cumulant on those very tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb

open Critical Critical.Interaction NonGaussian FirstZero.Ball Filter MeasureTheory QFTInfra.Foundation
open Critical.Rotation (productTest productTest_apply probes probes_bump radius_tendsto)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open IsingI.WickFour (integral_wick_mul)

variable {K : Kernel 2} {μ : FieldLaw 2} {M : MomentFamily 2}

private theorem moment_pair (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    {f : Fin 4 → RealTest} (hf : ∀ i, HasCompactSupport ⇑(f i)) (hd : Separate f)
    (i j : Fin 4) (hij : i < j) :
    let A := fun y : Config 2 2 => (K 2 ![0,0] y : ℂ) *
      ((f i (y 0) : ℂ) * (f j (y 1) : ℂ))
    Integrable A ∧
      ((∫ ω, ω (componentTest 0 (f i)) * ω (componentTest 0 (f j)) ∂μ.toMeasure : ℝ) : ℂ) =
        ∫ y, A y := by
  let g := IsingI.WickFour.pair f i j
  have hi := Matrix.injective_pair_iff_ne.mpr hij.ne
  have hs : Separate g := fun _ _ hab => hd (hi.ne hab)
  obtain ⟨_,hc,ht⟩ := NonGaussian.Wick.separated_tensor g (fun _ => hf _) hs
    (productTest g) (productTest_apply g)
  obtain ⟨h₁,h₂⟩ := (hk 2 ![0,0]).2 (productTest g) hc (Set.disjoint_left.mpr fun _ hy h => ht hy h)
  rw [Rotation.moment_product hm] at h₂
  simpa only [g,IsingI.WickFour.pair,productTest_apply,Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,mixedMoment,Complex.ofReal_mul] using And.intro h₁ h₂

theorem separated_zero (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (hz : ∀ x, Function.Injective x → loss K x = 0)
    {f : Fin 4 → RealTest} (hf : ∀ i, HasCompactSupport ⇑(f i)) (hd : Separate f) :
    fourthCumulant μ (EuclideanSpace.single 0 1) f = 0 := by
  have h₂ := moment_pair hm hk hf hd
  have hw := integral_wick_mul (fun _ _ y => (K 2 ![0,0] y : ℂ))
    (fun i y => (f i y : ℂ)) (fun i j hij => (h₂ i j hij).1)
  have hp (x : Config 2 4) (i j : Fin 4) : IsingI.WickFour.pair x i j = ![x i,x j] := by
    funext k
    fin_cases k <;> rfl
  have he : (RealWord μ (fun _ => 0) f : ℂ) =
      QFTModel.Ising3D.wickSum (fun i j =>
        ∫ y, (K 2 ![0,0] y : ℂ) * ((f i (y 0) : ℂ) * (f j (y 1) : ℂ))) := by
    rw [reading hm hk _ _ hf hd,integrate,← integral_complex_ofReal,← hw.2]
    apply integral_congr_ae
    filter_upwards [ae_injective_config 4] with x hx
    have ha := (sub_eq_zero.mp (hz x hx)).symm
    simp only [four,cost,pair] at ha
    erw [ha]
    simp only [hp,QFTModel.Ising3D.wickSum,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_prod]
  apply sub_eq_zero.mpr
  apply Complex.ofReal_injective
  change (RealWord μ (fun _ => 0) f : ℂ) = (wickSum (fun i j =>
    ∫ ω, ω (componentTest 0 (f i)) * ω (componentTest 0 (f j)) ∂μ.toMeasure) : ℝ)
  simpa only [wickSum,QFTModel.Ising3D.wickSum,Complex.ofReal_add,Complex.ofReal_mul,
    (h₂ 0 1 (by decide)).2,(h₂ 2 3 (by decide)).2,(h₂ 0 2 (by decide)).2,
    (h₂ 1 3 (by decide)).2,(h₂ 0 3 (by decide)).2,(h₂ 1 2 (by decide)).2] using he

theorem loss_ne_zero (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (hs : ∀ f, IsQuartet f → fourthCumulant μ (EuclideanSpace.single 0 1) f < 0) :
    ∃ x, Function.Injective x ∧ loss K x ≠ 0 := by
  by_contra! hz
  let x : Config 2 4 := fun i => ![(i.val : ℝ),0,0]
  have hx : Function.Injective x := by
    intro i j h
    have he : (i.val : ℝ) = j.val := congrFun h 0
    exact Fin.val_injective (by exact_mod_cast he)
  obtain ⟨j,hj⟩ := (eventually_separate hx radius_tendsto (probes_bump x)).exists
  have hf (i) := probes_bump x j i
  have hu : IsQuartet (probes x j) := by
    intro i
    refine ⟨fun he => ?_,(hf i).nonneg⟩
    have h := (hf i).mass
    simp [he] at h
  exact (hs _ hu).ne (separated_zero hm hk hz (fun i => (hf i).hasCompactSupport) hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb

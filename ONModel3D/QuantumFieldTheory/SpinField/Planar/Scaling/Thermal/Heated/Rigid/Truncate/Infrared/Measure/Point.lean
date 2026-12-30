module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Measure.Site

/-! Pointwise convergence of the signed magnetic words in the mean and response columns. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}


open Uniqueness.Rank.Radial.Angular
open Stress.Shear.Net.Quadrature (tile)
open Stress.Insertion.Radial.Buffer (mass_nonneg)
open NonGaussian.Bridge.Arm (readCharge)
open Infrared.Moving (pairer pairer_apply)
open Infrared.Moving.Copy (center_eq sign_test)
open Dose.Neutral.Dipole (vacuum emptyWord)

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {n : ℕ} {l : ℕ → Observable → ℝ} {x : Magnetic r.K Δ}
    {a b : ℕ → Site} {N : ℕ → ℝ}

open Heat.Sign (charge coefficient)
open Dose.Neutral.Dipole (raw_inner vacuum_weight)
open Dose.Neutral.Fourier (cosine_test)

theorem charge_expansion {β : ℝ} {R : ℕ} {L : Observable → ℝ} (hL : Reader β R L)
    (u : ℝ) (q : Fin n → Bool) (z : Fin n → Site) :
    u^n * L (Heat.cosine (charge q z)) =
      ∑ j, coefficient q j * L (Heat.Component.test u j z) := by
  have hc (j) : Continuous (Heat.Component.test u j z) := by
    unfold Heat.Component.test
    fun_prop
  rw [← hL.sum Finset.univ _ hc,← hL.smul _ _ (Heat.cosine (charge q z)).continuous]
  congr 1
  funext σ
  rw [Pi.smul_apply,smul_eq_mul]
  have he : Heat.cosine (charge q z) σ =
      ∑ j : Fin n → Fin 2, coefficient q j * ∏ i, (σ (z i)).val (j i) :=
    Heat.Sign.expand q z σ
  rw [he,Finset.mul_sum]
  simp only [Heat.Component.test,Finset.prod_mul_distrib,Fin.prod_const]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem response_limit (hp : ∀ i, 0 < readCharge (m.law i) (dipole (a i) (b i)))
    (hl : AtCentre m.u m.β (fun i => response (m.law i) (a i) (b i) (N i)))
    (hx : m.Limit r (fun i => response (m.law i) (a i) (b i) (N i)) x)
    (q : Fin n → Bool) {z : Config 2 n} (hz : Good z) :
    Tendsto (fun i => (m.data r a b N).read i (((m.data r a b N).probe i).mode q z))
      atTop (𝓝 (Response.moment x q z)) := by
  rw [Response.moment,Response.point,real_inner_smul_right,cosine_test]
  have ht := tendsto_finsetSum Finset.univ fun j _ =>
    (Limit.state m r hx hz j (m.site_limit z)).const_mul (coefficient q j)
  refine (ht.const_mul (∏ j, Buffer.mass Δ (z j))).congr' ?_
  filter_upwards [hl.reader] with i hi
  rw [mode_read _ _ hp,charge_expansion hi]

include hd

theorem vacuum_value {z : Config 2 n} (hz : Good z) (c : Fin n → Fin 2) :
    ⟪vacuum r.K Δ,state (magneticExtension r.K) Δ c z⟫_ℝ = r.K n c z := by
  have he (k : ℕ) (h : k = n) :
      r.K k (c ∘ Fin.cast h) (z ∘ Fin.cast h) = r.K n c z := by subst k; rfl
  rw [state,dite_eq_left hz,vacuum,raw_inner hd.geometry,vacuum_weight,inv_one,one_mul]
  erw [Fin.append_left_nil emptyWord.label (hz.word c).label rfl,
    Fin.append_left_nil emptyWord.outer (hz.word c).point rfl]
  exact he _ (Nat.zero_add _)

theorem mean_limit (a b : ℕ → Site) (N : ℕ → ℝ)
    (q : Fin n → Bool) {z : Config 2 n} (hz : Good z) :
    Tendsto (fun i => (m.data r a b N).mean i (((m.data r a b N).probe i).mode q z))
      atTop (𝓝 (Response.moment (vacuum r.K Δ) q z)) := by
  rw [Response.moment,Response.point,real_inner_smul_right,cosine_test]
  simp only [vacuum_value r hd hz]
  have ht := tendsto_finsetSum Finset.univ fun j _ =>
    (m.magnetic_limit r hd strictMono_id j hz.1 (m.site_limit z)).const_mul (coefficient q j)
  refine (ht.const_mul (∏ j, Buffer.mass Δ (z j))).congr fun i => ?_
  rw [mode_mean,Heat.Sign.read_eq]
  simp only [Heat.Component.reading_eq,id_eq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg ((∏ j, Buffer.mass Δ (z j)) * ·)
    (mul_left_comm _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

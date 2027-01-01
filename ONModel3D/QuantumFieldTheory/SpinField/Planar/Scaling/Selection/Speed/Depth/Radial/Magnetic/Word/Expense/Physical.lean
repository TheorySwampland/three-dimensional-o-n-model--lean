module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Turn

/-! Lift reversal and the wired estimate to arbitrary finite records on the actual letter cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

open Critical hiding halfTurn
open Finset TreeJet MeasureTheory NonGaussian Stress.Fixed
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Chain.Scale.Report.Gain (Flips)
open Chain.Scale.Report.Gain.Carrier (reader)
open Equator.Window.Ramp.Budget.Trial.Relay (turn FirstRate)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {L m r d : ℕ} {S : Finset Site} {o : Site} {K : ℝ} {ν : State}
    {D E : Set Site} {P : Sensor A 0 L} {V : Kernel (↥S → A) I}
    {T : Kernel (↥S → A) J} {Q : Model (↥S → A)}
    {e : Equiv.Perm I} {a : Equiv.Perm A}

theorem flip_obs (hP : Flips P a) (hV : Commutes V (flip a ↥S) e) (σ : Ω) (i : I) :
    V.obs P (e i) (turn (-1) σ) = V.obs P i σ := by
  change (∑ w : ↥S → A, (∏ j, (P.read (turn (-1) σ) j.val).mass (w j)) *
    V.prob w (e i)) = ∑ w : ↥S → A, (∏ j, (P.read σ j.val).mass (w j)) * V.prob w i
  symm
  refine Fintype.sum_equiv (flip a ↥S) _ _ fun w => ?_
  exact (congrArg₂ (· * ·) (prod_congr rfl fun j _ => hP σ j.val (w j)) (hV w i)).symm

theorem flip_value (hP : Flips P a) (hV : Commutes V (flip a ↥S) e) {g : I → ℝ}
    (hg : ∀ i, g (e i) = -g i) (σ : Ω) :
    V.value P g (turn (-1) σ) = -V.value P g σ := by
  rw [Kernel.value,Kernel.value,← sum_neg_distrib]
  symm
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [flip_obs hP hV,hg,mul_neg]

theorem original_bounded (P : Sensor A 0 L) (V : Kernel (↥S → A) I) (g : I → ℝ) :
    IsBoundedObservable (V.value P g) :=
  ⟨V.value_measurable P g,‖g‖,V.value_le P (fun i =>
    (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm g i))⟩

theorem value_abs (P : Sensor A 0 L) (V : Kernel (↥S → A) I) (g : I → ℝ) (σ : Ω) :
    |V.value P g σ| ≤ V.value P (fun i => |g i|) σ := by
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => le_of_eq ?_)
  rw [abs_mul,abs_of_nonneg (V.obs_nonneg P i σ)]

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem total_joint (hq : Measured P ν Q) (hv : V.Uses D) (ht : T.Uses E)
    (hd : Disjoint D E) (g : I → ℝ) (j : J) :
    (∫ σ, V.value P g σ * T.obs P j σ ∂ν.toMeasure) =
      ∑ i, Q.charge (T.join V) (j,i) * g i := by
  have he (σ : Ω) : V.value P g σ * T.obs P j σ =
      ∑ i, (T.join V).obs P (j,i) σ * g i := by
    simp only [Kernel.obs_join P ht hv hd.symm,Kernel.value,sum_mul]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ =>
    (((T.join V).obs_test P (j,i)).integrable _).mul_const _)]
  exact sum_congr rfl fun i _ => by
    rw [integral_mul_const,Kernel.obs_charge _ P Q hq]

theorem physical (hν : IsFreeBoundaryState betaChi ν) (hP : Flips P a) (hq : Measured P ν Q)
    (hr : r ≤ d) (h : FirstRate ν o r d K) (hK : 0 ≤ K)
    (hv : V.Uses D) (ht : T.Uses E) (hd : Disjoint D E)
    (h₁ : ∀ i ∈ D, ↑(Block.tile 0 L i) ⊆ (StatisticalMechanics.move o (box r) : Set Site))
    (h₂ : ∀ i ∈ E, ↑(Block.tile 0 L i) ⊆ (StatisticalMechanics.move o (box d) : Set Site)ᶜ)
    (hV : Commutes V (flip a ↥S) e) :
    Contracts Q T V e (2 * (K * leg ν d / leg ν r)) := by
  refine Contracts.of_joint fun g hg j => ?_
  rw [← total_joint hq hv ht hd g j,← total_joint hq hv ht hd (fun i => |g i|) j]
  have hb : IsBoundedObservable (T.obs P j) := ⟨T.obs_measurable P j,1,(T.obs_test P j).2⟩
  have hc := original_bounded P V g
  refine (joint_charge hν hr h hc (hv.value P h₁ g) (flip_value hP hV hg)
    hb (ht.obs P h₂ j) (T.obs_nonneg P j)).trans ?_
  have hn := leg_pos hν r
  have hm := leg_pos hν d
  exact mul_le_mul_of_nonneg_left (integral_mono ((hc.abs.mul hb).integrable _)
    (((original_bounded P V (fun i => |g i|)).mul hb).integrable _)
    (fun σ => mul_le_mul_of_nonneg_right (value_abs P V g σ) (T.obs_nonneg P j σ)))
    (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end

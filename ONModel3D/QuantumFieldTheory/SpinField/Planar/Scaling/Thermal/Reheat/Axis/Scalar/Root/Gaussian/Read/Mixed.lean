module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Point
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Quadrature
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A product of smeared fields is read by point spins outside the supports of
the tests. Along a realization the readings converge to an integral of the
separated magnetic kernel, for all outer points with the same limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress (position)
open Reheat.Integral (edge pairs tests compact)
open Collision (rounded rounded_dist tendsto_rounded)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {η c C ρ : ℝ} {m n : ℕ}

/-- The product of finitely many smeared field components on one row. -/
def product (S : LatticeFamily) (a z : Spacing) (l : Fin m → Fin 2) (f : Fin m → RealTest)
    (σ : Ω) : ℝ := ∏ i, (z.val • S a σ) (componentTest (l i) (f i))

/-- The limiting value of a mixed reading. -/
def mixedValue (Q : FieldLaw 2) (l : Fin m → Fin 2) (f : Fin m → RealTest) (l' : Fin n → Fin 2)
    (y : Config 2 n) : ℝ :=
  ∫ x : Config 2 m, Equator.Magnetic.kernel Q (m+n) (Fin.append l l') (Fin.append x y) *
    ∏ i, f i (x i)

private theorem reading (hS : IsRawField S) (b : Length.Band) {a : Spacing} (ha : a.val ≤ 1)
    (z : Spacing) (l : Fin m → Fin 2) (f : Fin m → RealTest) (l' : Fin n → Fin 2)
    (w : Fin n → Site) :
    Integrable (fun x : Config 2 m => z.val^(m+n) * spinMoment (XY.freeState b) (Fin.append l l')
        (Fin.append (Collision.cell a ∘ x) w) * tests a f x) ∧
      entry b z (product S a z l f) l' w =
        ∫ x : Config 2 m, z.val^(m+n) * spinMoment (XY.freeState b) (Fin.append l l')
          (Fin.append (Collision.cell a ∘ x) w) * tests a f x := by
  let P (σ : Ω) := ∏ k, (σ (w k)).val (l' k)
  have hP : Continuous P := word_continuous l' w
  obtain ⟨h₁,h₂⟩ := Forecast.quadrature_tensor hS b ha z hP l f
  have he (x : Config 2 m) : z.val^n * entry b z P l (Collision.cell a ∘ x) =
      z.val^(m+n) * spinMoment (XY.freeState b) (Fin.append l l')
        (Fin.append (Collision.cell a ∘ x) w) := by
    rw [entry,← mul_assoc,← pow_add,add_comm n m]
    refine congrArg (z.val^(m+n) * ·) (integral_congr_ae (.of_forall fun σ => ?_))
    simp only [P,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
    exact (mul_comm (∏ k, (σ (w k)).val (l' k)) (∏ i, (σ (Collision.cell a (x i))).val (l i))).trans
      (congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun i _ => congrArg (σ (Collision.cell a (x i))).val.ofLp
          (Fin.append_left l l' i).symm)
        (Finset.prod_congr rfl fun k _ => congrArg (σ (w k)).val.ofLp
          (Fin.append_right l l' k).symm))
  have hf (x : Config 2 m) : z.val^(m+n) * spinMoment (XY.freeState b) (Fin.append l l')
      (Fin.append (Collision.cell a ∘ x) w) * tests a f x =
        z.val^n * (entry b z P l (Collision.cell a ∘ x) * tests a f x) := by
    rw [← he,mul_assoc]
  simp_rw [hf]
  refine ⟨h₁.const_mul _,?_⟩
  rw [integral_const_mul,← h₂]
  refine congrArg _ (integral_congr_ae (.of_forall fun σ => ?_))
  exact mul_comm (∏ i, (z.val • S a σ) (componentTest (l i) (f i))) (∏ k, (σ (w k)).val (l' k))

private theorem limit_point (h : Realization S b a z Q) (hS : IsRawField S)
    (l : Fin m → Fin 2) (f : Fin m → RealTest) (l' : Fin n → Fin 2) {y : Config 2 n}
    (hy : Function.Injective y) (hsep : ∀ i k, y k ∉ tsupport ⇑(f i))
    {w : ℕ → Fin n → Site} (hw : Tendsto (fun j => position (a j) ∘ w j) atTop (𝓝 y))
    {x : Config 2 m} (hx : Function.Injective x) :
    Tendsto (fun j => (z j).val^(m+n) * spinMoment (XY.freeState (b j)) (Fin.append l l')
      (Fin.append (Collision.cell (a j) ∘ x) (w j)) * tests (a j) f x) atTop
      (𝓝 (Equator.Magnetic.kernel Q (m+n) (Fin.append l l') (Fin.append x y) *
        ∏ i, f i (x i))) := by
  have ha := Ratio.tendsto_atBot_of_vanishing h.fine
  by_cases hi : ∃ i k, x i = y k
  · obtain ⟨i,k,he⟩ := hi
    have h₀ : f i (x i) = 0 := image_eq_zero_of_notMem_tsupport (he ▸ hsep i k)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h₀,mul_zero]
    refine tendsto_const_nhds.congr' ?_
    have hopen : (tsupport ⇑(f i))ᶜ ∈ 𝓝 (x i) :=
      (isClosed_tsupport _).isOpen_compl.mem_nhds (he ▸ hsep i k)
    filter_upwards [((tendsto_rounded (x i)).comp ha).eventually hopen] with j hj
    have : tests (a j) f x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hj)
    rw [this,mul_zero]
  push Not at hi
  have hinj : Function.Injective (Fin.append x y) := by
    intro i j
    refine Fin.addCases (fun i' => ?_) (fun k => ?_) i <;>
      refine Fin.addCases (fun j' => ?_) (fun k' => ?_) j <;> intro hij
    · simp only [Fin.append_left] at hij
      exact congrArg _ (hx hij)
    · simp only [Fin.append_left,Fin.append_right] at hij
      exact (hi _ _ hij).elim
    · simp only [Fin.append_left,Fin.append_right] at hij
      exact (hi _ _ hij.symm).elim
    · simp only [Fin.append_right] at hij
      exact congrArg _ (hy hij)
  have ht := h.moving hS (Fin.append l l') hinj
    (x := fun j => Fin.append (Collision.cell (a j) ∘ x) (w j)) (tendsto_pi_nhds.mpr fun i => by
      refine Fin.addCases (fun i' => ?_) (fun k => ?_) i
      · simp only [Function.comp_apply,Fin.append_left]
        exact (tendsto_rounded (x i')).comp ha
      · simp only [Function.comp_apply,Fin.append_right]
        exact (tendsto_pi_nhds.mp hw) k)
  exact ht.mul (tendsto_finsetProd Finset.univ fun j _ =>
    ((f j).continuous.tendsto (x j)).comp ((tendsto_rounded _).comp ha))

theorem mixed_limit (h : Realization S b a z Q) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (l : Fin m → Fin 2) {f : Fin m → RealTest}
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (l' : Fin n → Fin 2) {y : Config 2 n}
    (hy : Function.Injective y) (hρ : 0 < ρ)
    (hsep : ∀ i k, ∀ x ∈ tsupport ⇑(f i), 4*ρ ≤ ‖x - y k‖)
    (hself : ∀ k k', k ≠ k' → 4*ρ ≤ ‖y k - y k'‖)
    {w : ℕ → Fin n → Site} (hw : Tendsto (fun j => position (a j) ∘ w j) atTop (𝓝 y)) :
    Tendsto (fun j => entry (b j) (z j) (product S (a j) (z j) l f) l' (w j)) atTop
      (𝓝 (mixedValue Q l f l' y)) := by
  obtain ⟨B,hB,hgrid⟩ := Reheat.Integral.grid h hS hg hη hc hC
  obtain ⟨K,A,hK,hp,hA,hcut⟩ := compact hf
  let B' := B * (1 + ρ ^ (-(2:ℝ)))
  have hB' : B ≤ B' := le_mul_of_one_le_right hB.le (le_add_of_nonneg_right (by positivity))
  have hB₀ : 0 ≤ B' := hB.le.trans hB'
  obtain ⟨Y,hY⟩ := section_integrable hK hp m n B'
  have hedge {u v : Point 2} (huv : ρ ≤ ‖u - v‖) : edge B (u,v) ≤ B' := by
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hB.le
    exact Real.rpow_le_rpow_of_nonpos hρ huv (by norm_num)
  have hb : ∀ᶠ j in atTop, ∀ᵐ x : Config 2 m ∂volume,
      ‖(z j).val^(m+n) * spinMoment (XY.freeState (b j)) (Fin.append l l')
        (Fin.append (Collision.cell (a j) ∘ x) (w j)) * tests (a j) f x‖ ≤
        (Reheat.Integral.box K m).indicator
          (fun x => pairs (edge B') Finset.univ (Fin.append x Y)) x * A := by
    filter_upwards [hgrid,Tendsto.eventually_le_const zero_lt_one h.fine,
      Tendsto.eventually_le_const hρ h.fine,Metric.tendsto_nhds.mp hw ρ hρ] with j hj ha₁ haρ hnear
    filter_upwards [ae_injective_config m] with x hx
    have hnear' (k) : ‖position (a j) (w j k) - y k‖ ≤ ρ := by
      rw [← dist_eq_norm]
      exact (dist_le_pi_dist _ y k).trans hnear.le
    have hpairs : 0 ≤ (Reheat.Integral.box K m).indicator
        (fun x => pairs (edge B') Finset.univ (Fin.append x Y)) x :=
      Set.indicator_nonneg (fun x _ => Pairing.pairSum_nonneg
        (fun _ _ => mul_nonneg hB₀ (by positivity)) _) x
    rw [Real.norm_eq_abs,abs_mul]
    by_cases ht : tests (a j) f x = 0
    · rw [ht,abs_zero,mul_zero]
      exact mul_nonneg hpairs hA
    rw [Set.indicator_of_mem ((hcut _ ha₁ x).2 ht)]
    refine mul_le_mul ?_ (hcut _ ha₁ x).1 (abs_nonneg _) ?_
    · have hsup (i) : rounded (a j) (x i) ∈ tsupport ⇑(f i) := subset_tsupport _ fun h₀ =>
        ht (Finset.prod_eq_zero (Finset.mem_univ i) h₀)
      have hcell (k) : Collision.cell (a j) (position (a j) (w j k)) = w j k :=
        Heated.Insertion.cell_position _ _
      have hfar (i k) : ρ ≤ ‖x i - position (a j) (w j k)‖ := by
        have h₁ := hsep i k _ (hsup i)
        have h₂ := (rounded_dist (a j) (x i)).trans haρ
        rw [dist_eq_norm] at h₂
        have h₃ : rounded (a j) (x i) - y k = (rounded (a j) (x i) - x i) +
          (x i - position (a j) (w j k)) + (position (a j) (w j k) - y k) := by abel
        have h₄ := (norm_add_le (rounded (a j) (x i) - x i + (x i - position (a j) (w j k)))
          (position (a j) (w j k) - y k)).trans (add_le_add (norm_add_le _ _) le_rfl)
        rw [← h₃] at h₄
        linarith [hnear' k]
      have hout (k k') (hk : k ≠ k') :
          ρ ≤ ‖position (a j) (w j k) - position (a j) (w j k')‖ := by
        have h₁ := hself k k' hk
        have h₃ : y k - y k' = -(position (a j) (w j k) - y k) +
          (position (a j) (w j k) - position (a j) (w j k')) +
          (position (a j) (w j k') - y k') := by abel
        have h₄ := (norm_add_le (-(position (a j) (w j k) - y k) +
          (position (a j) (w j k) - position (a j) (w j k')))
          (position (a j) (w j k') - y k')).trans (add_le_add (norm_add_le _ _) le_rfl)
        rw [← h₃,norm_neg] at h₄
        linarith [hnear' k,hnear' k']
      have hne {u v : Point 2} (huv : ρ ≤ ‖u - v‖) : u ≠ v := fun he => by
        rw [he,sub_self,norm_zero] at huv
        linarith
      refine mixed_wick (b j) (z j) _ _ _ x Y hB₀ hB'
        (fun i i' hi => hj _ _ (hx.ne hi)) (fun i k => ?_) (fun k k' hk => ?_)
      · have h₁ := hj _ _ (hne (hfar i k))
        rw [hcell] at h₁
        exact h₁.trans (hedge (hfar i k))
      · have h₁ := hj _ _ (hne (hout k k' hk))
        rw [hcell,hcell] at h₁
        exact h₁.trans (hedge (hout k k' hk))
    · exact Pairing.pairSum_nonneg (fun _ _ => mul_nonneg hB₀ (by positivity)) _
  have ha := Tendsto.eventually_le_const zero_lt_one h.fine
  have hlim := tendsto_integral_filter_of_dominated_convergence _
    (ha.mono fun j hj => (reading hS (b j) hj (z j) l f l' (w j)).1.aestronglyMeasurable) hb
    (hY.mul_const A) ((ae_injective_config m).mono fun x hx =>
      limit_point h hS l f l' hy (fun i k hk => by
        have := hsep i k _ hk
        rw [sub_self,norm_zero] at this
        linarith) hw hx)
  exact hlim.congr' (ha.mono fun j hj => (reading hS (b j) hj (z j) l f l' (w j)).2.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read
end

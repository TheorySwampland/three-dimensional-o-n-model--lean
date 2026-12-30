module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Run
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Truncate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Across a fixed lag the true high moment controls the response
difference at the price of at most exponential growth. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open NonGaussian (betaChi)
open Meet.Reading (Hilbert)
open Real (exp)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Spin
open Chain.Scale.Report.Gain.Carrier.Feedback
open Recovery.Layer.Band (Tree.Visits)
open Recovery.Layer.Band.Tree (one combine extent power width_extent width_combine)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical ENNReal

local notation "Ω" => SpinConfiguration 2

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    {m s n : ℕ} {K : Channel (width m) B} {c : Law B}
    {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)}
    {q : ℕ → Letters B} {κ δ C η : ℝ} {U : ℕ → E → Ω → ℝ} {π : ℕ → (Ω → ℝ) → E}
    {𝒱 : ℕ → Set (Ω → B → ℝ)} {h : Stage ν m s n K c β ℓ P q κ δ C η U π 𝒱}

variable {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)} {k a j r : ℕ} {d S D L T R : ℝ}

private theorem width_cost (m : ℕ) (L : ℝ) (l : ℕ) :
    (width m:ℝ)^(3*l) ≤ cost m L^l := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    ((le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (mul_self_nonneg L))).trans
      (le_add_of_nonneg_right zero_le_one)) l

theorem Budget.compare (hp : Budget h Λ k d S D) (hk : 1 ≤ k) (hd : 0 < d)
    (hS : 0 < S) (hD : 0 < D) (hL : 0 < L) (haj : a ≤ j) (hj : j ≤ n+1)
    {X Y : Hilbert (q a)} {b b' : ℕ → E} (hX : Bound (q a) (2*k) d T (X-Y))
    (hb : ∀ i ∈ Ico a j, ‖b' i-b i‖ ≤ L*(cost m L^(i-a)*T))
    (hY : Bound (q j) k d R (h.run Λ a Y b' j)) :
    Bound (q j) k d (R + S*(1+D*L)*(2*cost m L)^(j-a)*T) (h.run Λ a X b j) := by
  let W := cost m L
  have hW : 1 ≤ W := cost_one m L
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have hT := hX.nonneg
  let Z (i : ℕ) := h.run Λ (i+1) (h.next i (Λ i (b' i-b i))) 0 j
  let A := S*(W^(j-a)*T)
  have hA : 0 ≤ A := by unfold A; positivity
  have hZ (i) (hi : i ∈ Ico a j) : Bound (q j) k d (D*L*A) (Z i) := by
    obtain ⟨hai,hij⟩ := mem_Ico.mp hi
    have hz := hp.pass (a := i+1) hij hj (hp.launch i (by omega) (b' i-b i))
    refine hz.mono le_rfl le_rfl ?_
    calc
      _ ≤ S*(W^(j-(i+1))*(D*(L*(W^(i-a)*T)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (width_cost _ _ _)
          (mul_le_mul_of_nonneg_left (hb i hi) hD.le) (by positivity) (by positivity)) hS.le
      _ = D*L*(S*(W^(j-(i+1)+(i-a))*T)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hW (by omega : j-(i+1)+(i-a) ≤ j-a)) hT)
        hS.le) (by positivity)
  have hsum := Bound.sum hk hd hZ
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico] at hsum
  have hz := (hp.pass haj hj hX).mono le_rfl le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (width_cost m L (j-a)) hT) hS.le)
  rw [difference h haj X Y b b']
  refine (hY.add (hz.add hsum hk hd) hk hd).mono le_rfl le_rfl (add_le_add le_rfl ?_)
  have h₁ : ((j-a:ℕ):ℝ) ≤ (2:ℝ)^(j-a) := by exact_mod_cast (Nat.lt_two_pow_self (n := j-a)).le
  calc
    A+((j-a:ℕ):ℝ)*(D*L*A) ≤ 2^(j-a)*A+2^(j-a)*(D*L*A) :=
      add_le_add (le_mul_of_one_le_left hA (one_le_pow₀ (by norm_num)))
        (mul_le_mul_of_nonneg_right h₁ (by positivity))
    _ = _ := by unfold A W; rw [mul_pow]; ring

private theorem integral_le_word {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {p : Letters A} (f : Word A r → ℝ) (hk : 0 < k) :
    ∫ w, |f ((box r).restrict w)| ∂p.toMeasure ≤
      lpNorm ((Hilbert.tests p).expand (box r) f) k p.toMeasure := by
  have he := expand_power (p := p) f (k := 1) one_pos
  simp only [pow_one] at he
  rw [← he,← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono (Transport.expand_memLp p (box r) f k).ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hk))

theorem Budget.layer (hp : Budget h Λ k d S D) (hk : 1 ≤ k) (hd : 0 < d)
    (hS : 0 < S) (hD : 0 < D) (hL : 0 < L) (hν : IsFreeBoundaryState betaChi ν)
    (hc : ∀ i < n, Charge ν (width (ℓ i)) L (U i) (π i)) (haj : a ≤ j) (hj : j ≤ n+1)
    {u : ℕ} (hr : r ≤ core m u) (f g : Word B r → ℝ)
    (hfg : lpNorm ((Hilbert.tests (q a)).expand (box r) (f-g)) (2*(2*k):ℕ) (q a).toMeasure ≤ T)
    (hg : Bound (q j) k d R (h.run Λ a ((Hilbert.tests (q a)).expand (box r) g)
      (start m P U π a u (fun w => g ((box r).restrict w))) j)) :
    let b := start m P U π a u (fun w => f ((box r).restrict w))
    let b' := start m P U π a u (fun w => g ((box r).restrict w))
    Bound (q j) k d (R + S*(1+D*L)*(2*cost m L)^(j-a)*(exp (d*r)*T))
      (h.run Λ a ((Hilbert.tests (q a)).expand (box r) f) b j) ∧
    (j < n+1 → ‖b j‖ ≤ ‖b' j‖+L*(cost m L^(j-a)*(exp (d*r)*T))) := by
  let F (w : Site → B) := f ((box r).restrict w)
  let G (w : Site → B) := g ((box r).restrict w)
  have hF : DependsOn F (box r : Set Site) := fun _ _ e => congrArg f
    (funext fun i => e i.val (Finset.mem_coe.mpr i.property))
  have hG : DependsOn G (box r : Set Site) := fun _ _ e => congrArg g
    (funext fun i => e i.val (Finset.mem_coe.mpr i.property))
  have h₁ : ∫ w, |F w-G w| ∂(q a).toMeasure ≤ exp (d*r)*T :=
    ((integral_le_word (p := q a) (f-g) (k := 2*(2*k)) (by omega)).trans hfg).trans
      (le_mul_of_one_le_left (le_trans lpNorm_nonneg hfg) (Real.one_le_exp (by positivity)))
  have hb (i : ℕ) (hi : i < n+1) :
      ‖start m P U π a u F i-start m P U π a u G i‖ ≤ L*(cost m L^(i-a)*(exp (d*r)*T)) :=
    (start_charge h hν hL hc hF hG hr hi).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₁ (pow_nonneg (zero_le_one.trans (cost_one _ _)) _)) hL.le)
  refine ⟨hp.compare hk hd hS hD hL haj hj ?_ (fun i hi => ?_) hg,fun hj' => ?_⟩
  · rw [← Meet.Correction.expand_apply,← Meet.Correction.expand_apply,← map_sub,Meet.Correction.expand_apply]
    exact Bound.word (k := 2*k) (f := f-g) (p := q a) hfg
  · rw [norm_sub_rev]
    exact hb i ((mem_Ico.mp hi).2.trans_le hj)
  · exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl (hb j hj'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.History
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Separated

/-! Dyadic charges with a designated ordinary endpoint. The only
distinguished distance is the inner cutoff. On the closed temperature
band a common positive lower bound absorbs all shorter scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window

open MeasureTheory NonGaussian NonGaussian.NearLeg
open Bridge Bridge.Arm Dipole
open Dipole.Label (Far labels_append)
open NearLeg.Label (localSites)
open NearLeg.Mirror (tip)
open Bridge.Occupation (SeparatedCharge)
open Qualification (amplitude)
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Return (Active)

/-- Ordinary and double costs at all allowed auxiliary displacements. -/
structure Ends (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ)
    (i : ℕ) (a b : Site) (S : Finset Site) (W : ℝ) : Prop where
  pay : 0 ≤ W
  distinct : a ≠ b
  left : ∀ x ∈ S, (2:ℝ)^i ≤ 8 * dist a x
  right : ∀ x ∈ S, (2:ℝ)^i ≤ 8 * dist b x
  root : twoPoint ν (b-a) ≤ W
  simple : ∀ x ∈ S, twoPoint ν (b-x) ≤ W
  sites : ∀ j : ℕ, 64*2^j ≤ 2^i → ∀ z ∈ localSites (↑S) a (2^j), twoPoint ν (b-z) ≤ W
  double : ∀ j : ℕ, 64*2^j ≤ 2^i → ∀ x ∈ S, ∀ t,
    fourPoint ν x x b (tip (2^j) t x) ≤ width ν ρ j * W

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ W : ℝ}
    {i l m D L : ℕ} {a b : Site} {S : Finset Site}

theorem ends (h : Input ν ρ i b S W) : Ends ν ρ i 0 b S W :=
  ⟨h.pay,h.distinct,h.left,h.right,by rw [sub_zero]; exact h.root,h.simple,
    fun _ hj => h.sites hj,h.double⟩

private theorem small_balanced (hν : Active ν) (m l : ℕ) (h : Ends ν ρ i a b S W) :
    Balanced ν a b S m l ((2*m+1)*W) := by
  intro X Y hm _ hs _
  let p := (labels X / labels Y)^2 * (evaluation a / evaluation b)
  have he : p⁻¹ / 1 = evaluation b * labels (Y++Y) / labels (a::(X++X)) := by
    simp only [p,div_one,labels_cons,labels_append,sq]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul,ofMul_inv]
    abel
  have ht := hν.corr_leg p⁻¹ 1 b _ _ he
  rw [corr_inv,corr_one,mul_one] at ht
  refine ht.trans ((legSum_mono (g := fun _ => W) ?_).trans ?_)
  · intro z hz
    rw [one_mul,hν.corr_dipole]
    refine (mul_le_of_le_one_left (hν.twoPoint_nonneg _) (corr_le_one _ _)).trans ?_
    rcases List.mem_cons.mp hz with rfl|hz
    · exact h.root
    exact h.simple z (hs z (List.mem_append_left Y ((List.mem_append.mp hz).elim id id)))
  · rw [legSum_const,List.length_cons,List.length_append]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : X.length+X.length+1 ≤ 2*m+1)) h.pay

def Both (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b : Site)
    (S : Finset Site) (m l : ℕ) (K : ℝ) : Prop :=
  SeparatedCharge ν a b S m l K ∧ Balanced ν a b S m l K

theorem Both.mono {U V : ℝ} (h : Both ν a b S m l U) (hle : U ≤ V) : Both ν a b S m l V :=
  ⟨fun X Y hm he hs ht => (h.1 X Y hm he hs ht).trans hle,
    fun X Y hm he hs ht => (h.2 X Y hm he hs ht).trans hle⟩

private theorem small (hν : Active ν) (hρ : 0 ≤ ρ) (m : ℕ) (h : Ends ν ρ i a b S W)
    (hl : 0 < l) (hu : l ≤ 8*L) {K : ℝ} (hK : 0 < K)
    (hk : 2*m+1 ≤ K * amplitude ν 1 ^ m) :
    Both ν a b S m l (K * ((8*(L:ℝ))^ρ)^m * budget ν ρ i ^ m * ((l:ℝ)^(-ρ))^m * W) := by
  have he := width_le hν hρ (Nat.zero_le i) hl
    (C := 8*(L:ℝ)) (by rw [pow_zero,mul_one]; exact_mod_cast hu)
  have hb : amplitude ν 1 ≤ (8*(L:ℝ))^ρ * budget ν ρ i * (l:ℝ)^(-ρ) :=
    (by simpa only [budget,pow_zero,Real.one_rpow,one_mul] using budget_floor ν ρ 0 :
      amplitude ν 1 ≤ width ν ρ 0).trans he
  have hp : Both ν a b S m l ((2*m+1)*W) := by
    refine ⟨?_,small_balanced hν m l h⟩
    intro X Y hx hy ht hd
    exact (short hν m l h.pay h.simple X Y hx hy ht hd).trans
      (mul_le_mul_of_nonneg_right (by linarith) h.pay)
  exact hp.mono (mul_le_mul_of_nonneg_right
    ((hk.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hν.amplitude_pos _).le hb _) hK.le)).trans_eq
      (by rw [mul_pow,mul_pow]; ring)) h.pay)

theorem separated_charge (hρ : 0 ≤ ρ) (m D : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β : Band) {i a b S W}, Ends (XY.freeState β) ρ i a b S W →
      ∀ l : ℕ, 1 ≤ l → l ≤ D*2^i → Both (XY.freeState β) a b S m l
        (K * budget (XY.freeState β) ρ i ^ m * ((l:ℝ)^(-ρ))^m * W) := by
  obtain ⟨M,C,hM,hC,h⟩ := separated m
  let L := M+64*D
  have hL : 0 < L := by unfold L; omega
  let e := Critical.Drop.axial (XY.freeState (NonGaussian.betaChi / 2)) 1 ^ 2
  have he : 0 < e := sq_pos_of_pos (free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _)
  let K := max C ((2*m+1) / e ^ m)
  have hk : 0 < K := hC.trans_le (le_max_left _ _)
  refine ⟨K * ((8*(L:ℝ))^ρ)^m,by positivity,?_⟩
  intro β i a b S W hi l hl hu
  let ν := XY.freeState (β : ℝ)
  have hν : Active ν := Active.band β
  have hw := hi.pay
  have ht := budget_pos hν ρ i
  by_cases hm : 4*L ≤ l
  · obtain ⟨j,hj,hj'⟩ := auxiliary_index hL hm
    have hd : 0 < D := Nat.pos_of_mul_pos_right (hl.trans hu)
    have hs : 64*2^(j+2) ≤ 2^i := by
      apply Nat.le_of_mul_le_mul_left _ hd
      rw [← Nat.mul_assoc,Nat.mul_comm D 64]
      exact (Nat.mul_le_mul_right _ (by unfold L; omega : 64*D ≤ L)).trans (hj.trans hu)
    have hj₂ : j+2 ≤ i := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 64)).trans hs)
    let B := (8*(L:ℝ))^ρ * budget ν ρ i * (l:ℝ)^(-ρ)
    have hb : 0 ≤ B := by unfold B; positivity
    have hB : width ν ρ j ≤ B :=
      width_le hν hρ (by omega) hl (by exact_mod_cast hj')
    have hB' : width ν ρ (j+2) ≤ B :=
      width_le hν hρ hj₂ hl (by
        have hm' : l ≤ 8*L * 2^(j+2) := hj'.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
        exact_mod_cast hm')
    have he : Both ν a b S m l (C * B^m * W) := h hν (by positivity : 0 < (2:ℕ)^(j+2))
      ((Nat.mul_le_mul_right _ (by unfold L; omega : M ≤ L)).trans hj) hi.distinct
      (fun x hx => NearLeg.distance hs (hi.left x hx)) (fun x hx => NearLeg.distance hs (hi.right x hx)) hw
      (B := B) (by
        rw [show (2:ℕ)^(j+2) / 4 = 2^j by rw [pow_add]; exact Nat.mul_div_cancel _ (by decide)]
        exact (Long.Range.self_le_dyadicWeight ..).trans hB)
      (hi.sites _ hs) (fun x hx t =>
        (hi.double _ hs x hx t).trans (mul_le_mul_of_nonneg_right hB' hw))
    refine he.mono ?_
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show C ≤ K from le_max_left _ _) (pow_nonneg hb m)) hw).trans_eq ?_
    unfold B ν
    rw [mul_pow,mul_pow]
    ring
  · refine small hν hρ m hi hl (by omega : l ≤ 8*L) hk ?_
    exact ((div_le_iff₀ (pow_pos he m)).mp (le_max_right C ((2*m+1) / e ^ m))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le (Ratio.floor β.property le_rfl) m) hk.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Slide

/-!
# Predictions of repeated differences

The constants depend on the order and on the power of the profile only.
The block, its extent, the displacement and the profile are arbitrary.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)
open Displacement.Fold (both pair side window scale top offset M skew)
open Displacement.Posterior (Local)
open Displacement.Report.Projection (turn)
open scoped Topology

open Gap.Compact (ApartAt)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable} {e l n k : ℕ}
  {u v : Site} {w : ℕ → ℝ} {κ B : ℝ}

theorem zero_box (n : ℕ) : (0 : Site) ∈ box n := box_real.mpr (by simp)

/-- A translate inside a larger cube costs one constant. -/
theorem shift_prediction {C : ℝ} (hC : 0 < C) (hc : ∀ n : ℕ, 0 < n →
      WallGate.Cost betaChi (box (4 * n)) (box n) (cubeWall (4 * n)) C)
    (hX : IsBoundedObservable X) {q s : ℕ} (hq : 0 < q) (hs : DependsOn X (box q : Set Site))
    (hv : ‖v‖ + ((4 * q : ℕ) : ℝ) ≤ ((s - 1 : ℕ) : ℝ)) (hs₀ : 0 < s) :
    prediction (shift v X) s ≤ C * prediction X q := by
  have hap : ApartAt (fun _ : Fin 1 => v) fun _ => q := fun i j hij =>
    (hij (Subsingleton.elim i j)).elim
  have h := Gap.Infinity.product_price (X := fun _ : Fin 1 => X) hap (fun _ => hq) hs₀
    (fun _ => moved_subset hv) hC (fun _ => hc q hq) (fun _ => hX) (fun _ => hs)
  have hb : boxWord (fun _ : Fin 1 => v) (fun _ => X) = shift v X := by
    funext σ
    rw [boxWord, Fin.prod_univ_one]
    rfl
  rwa [hb, pow_one, Fin.prod_univ_one] at h

theorem step_shift (u v : Site) (X : Observable) :
    shift v (step u X) = shift (v + u) X - shift v X := by
  funext σ
  change X (fun x => σ (v + (u + x))) - X (fun x => σ (v + x)) =
    X (fun x => σ (v + u + x)) - X (fun x => σ (v + x))
  simp only [add_assoc]

/-- At the first radius a difference of order i is a sum of translates. -/
theorem step_first (hX : IsBoundedObservable X) (hu : u ∈ box l) {s : ℕ}
    (hb : ∀ v ∈ box (k * l), prediction (shift v X) s ≤ B) (i : ℕ) :
    ∀ j, i + j = k → ∀ v ∈ box (j * l), prediction (shift v ((step u)^[i] X)) s ≤ 2 ^ i * B := by
  induction i with
  | zero =>
    intro j hj v hv
    rw [zero_add] at hj
    subst j
    simpa using hb v hv
  | succ i ih =>
    intro j hj v hv
    have h₁ := ih (j + 1) (by omega) (v + u) (by
      rw [show (j + 1) * l = j * l + l by ring]
      exact add_mem hv hu)
    have h₂ := ih (j + 1) (by omega) v (Cut.box_subset (Nat.mul_le_mul_right l (Nat.le_succ j)) hv)
    have hY := step_bounded hX u i
    rw [Function.iterate_succ_apply', step_shift]
    have h₃ := prediction_add_le (hY.translate (v + u)) ((hY.translate v).smul (-1)) s
    change prediction (shift (v + u) ((step u)^[i] X) + (-1 : ℝ) • shift v ((step u)^[i] X)) s ≤
      prediction (shift (v + u) ((step u)^[i] X)) s +
        prediction ((-1 : ℝ) • shift v ((step u)^[i] X)) s at h₃
    rw [prediction_smul, neg_one_smul, ← sub_eq_add_neg, abs_neg, abs_one, one_mul] at h₃
    rw [pow_succ]
    linarith only [h₁, h₂, h₃]

/-- Differences of order k gain the power k. -/
theorem step_prediction (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist) (k : ℕ)
    (hκ : 0 ≤ κ) : ∃ C : ℝ, 0 < C ∧ ∃ c : ℕ, 1 ≤ c ∧ ∀ (X : Observable) (e l : ℕ) (u : Site)
      (w : ℕ → ℝ), IsBoundedObservable X → DependsOn X (box e : Set Site) → 1 ≤ e →
        u ∈ box l → Rises κ e w → (∀ n, e ≤ n → 0 ≤ w n) →
          (∀ n, e ≤ n → prediction X n ≤ w n) → ∀ n : ℕ, c * max e l ≤ n →
            prediction ((step u)^[k] X) n ≤ C * (((max e l : ℕ) : ℝ) / n) ^ k * w n := by
  obtain ⟨D, hD, hm⟩ := Shell.mirror_bound_of_twist hν ht
  obtain ⟨T, hT, htr⟩ := Shell.transfers hν ht (by positivity : 0 ≤ κ + k)
  obtain ⟨P, hP, hc⟩ := WallGate.heatedPinning ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp htr
  let c := 16 * (max N (max (18 * 3 ^ k) (k + 1)))
  let G := D * 18 ^ κ * (9 * rate * 3 ^ κ) ^ k * (3 : ℝ) ^ (k * k)
  have hrate := rate_pos
  have hG : 0 < G := by positivity
  have hcN : N ≤ c := by unfold c; omega
  have hc₁ : 16 * (k + 1) ≤ c := by unfold c; omega
  have hc₂ : 18 * 3 ^ k ≤ c := by unfold c; omega
  have hc₀ : 0 < c := by omega
  have hcp : (0 : ℝ) < c := by exact_mod_cast hc₀
  refine ⟨T * (2 ^ k * (P * 16 ^ κ) * c ^ k + G), by positivity, 2 * c, by omega, ?_⟩
  intro X e l u w hX hs he hu hw hw₀ hp n hn
  let m := max e l
  have hem : e ≤ m := le_max_left _ _
  have hlm : l ≤ m := le_max_right _ _
  have hm₀ : 1 ≤ m := he.trans hem
  have hm₁ : (0 : ℝ) < m := by exact_mod_cast hm₀
  let s := c * m
  have hs₀ : c ≤ s := Nat.le_mul_of_pos_right c hm₀
  have hsn : 2 * s ≤ n := by
    refine le_trans (le_of_eq ?_) hn
    unfold s
    ring
  have hsm : 16 * (k + 1) * m ≤ s := Nat.mul_le_mul_right m hc₁
  have hkm : k * l ≤ k * m := Nat.mul_le_mul_left k hlm
  have hexp : 16 * (k + 1) * m = 16 * (k * m) + 16 * m := by ring
  have hbox := inBox_bounded ν hX hs
  have hsupp := (step_box hν hbox hu k).enlarge (by omega : e + k * l ≤ s)
  have hwn := hw₀ n (by omega)
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs₁ : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  -- the prediction on the first cube
  have hfirst : prediction ((step u)^[k] X) s ≤ 2 ^ k * (P * (16 ^ κ * w s)) := by
    have hq : e ≤ s / 8 := by omega
    have hback := hw.back hκ (c := 16) (by norm_num) hq (by omega) (Nat.div_le_self s 8)
      (by exact_mod_cast (by omega : s ≤ 16 * (s / 8))) (hw₀ s (by omega))
    have h := step_first (k := k) (B := P * (16 ^ κ * w s)) hX hu (s := s) (fun v hv => by
      refine (shift_prediction hP (fun q hq => (hc betaChi Threshold.betaChi_pos.le le_rfl q
        hq).1) hX (by omega : 0 < s / 8) (dependsOn_box_mono hq hs) ?_ (by omega)).trans
          (mul_le_mul_of_nonneg_left ((hp _ hq).trans hback) hP.le)
      have hv' := box_real.mp hv
      have hnat : k * l + 4 * (s / 8) ≤ s - 1 := by omega
      have hcast : ((k * l : ℕ) : ℝ) + ((4 * (s / 8) : ℕ) : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith only [hv', hcast]) k 0 (by omega) 0 (zero_box _)
    have hz : shift 0 ((step u)^[k] X) = (step u)^[k] X := by
      funext σ
      exact congrArg _ (funext fun x => congrArg σ (zero_add x))
    rwa [hz] at h
  have hmono := hw s n (by omega) (by omega)
  have htrans := hN s (hcN.trans hs₀) n hsn _ (step_bounded hX u k) hsupp.dependsOn
    (G * (m : ℝ) ^ k * ((n : ℝ) ^ κ * w n)) (by positivity) (fun h h₁ h₂ => by
      have hh₀ : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
      have hb : 18 * 3 ^ k * m ≤ h := (Nat.mul_le_mul_right m hc₂).trans (by omega)
      have hmir := step_mirror hν hD hm hκ hw hw₀ he hbox hp hu k h hb
      have hwh := hw h n (by omega) h₂
      calc
        _ ≤ (h : ℝ) ^ (κ + k) * (G * ((m : ℝ) / h) ^ k * w h) :=
          mul_le_mul_of_nonneg_left hmir (by positivity)
        _ = G * (m : ℝ) ^ k * ((h : ℝ) ^ κ * w h) := by
          rw [Real.rpow_add hh₀, Real.rpow_natCast, div_pow]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hwh (by positivity))
  have hpn := Real.rpow_pos_of_pos hn₀ (κ + k)
  refine le_of_mul_le_mul_left (htrans.trans ?_) hpn
  have h₁ : (s : ℝ) ^ (κ + k) * prediction ((step u)^[k] X) s ≤
      2 ^ k * (P * 16 ^ κ) * c ^ k * ((m : ℝ) ^ k * ((n : ℝ) ^ κ * w n)) := by
    calc
      _ ≤ (s : ℝ) ^ (κ + k) * (2 ^ k * (P * (16 ^ κ * w s))) :=
        mul_le_mul_of_nonneg_left hfirst (by positivity)
      _ = 2 ^ k * (P * 16 ^ κ) * c ^ k * ((m : ℝ) ^ k * ((s : ℝ) ^ κ * w s)) := by
        rw [Real.rpow_add hs₁, Real.rpow_natCast]
        have : (s : ℝ) ^ k = c ^ k * m ^ k := by
          rw [← mul_pow]
          congr 1
          exact Nat.cast_mul c m
        rw [this]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmono (by positivity)) (by positivity)
  calc
    _ ≤ T * (2 ^ k * (P * 16 ^ κ) * c ^ k * ((m : ℝ) ^ k * ((n : ℝ) ^ κ * w n)) +
        G * (m : ℝ) ^ k * ((n : ℝ) ^ κ * w n)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₁]) hT.le
    _ = _ := by
      change _ = _ * (_ * ((m : ℝ) / n) ^ k * w n)
      rw [Real.rpow_add hn₀, Real.rpow_natCast, div_pow]
      field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap.Scale
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Lift

/-! A common local second moment bound for all translations on a
large periodic graph. The cutoff in volume is chosen independently
of the particular marked representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap

open Filter NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube project)
open StatisticalMechanics.Susceptibility.Kernel (eventually_injOn)
open Critical (slidingConstant slidingConstant_pos)
open Four (Fits fits_child)

variable {ν : State} {δ A K h : ℝ} {m p k i j : ℕ}

def start (k m : ℕ) := (216 * ((2:ℝ)^k)^3)^m

def large (K : ℝ) (m p : ℕ) := tuplePrice m p * K * (216*125)^m

def budget (k m p : ℕ) (K : ℝ) := start k m + 2 * large K m p

theorem large_nonneg (hK : 0 < K) (m p : ℕ) : 0 ≤ large K m p := by
  unfold large tuplePrice
  positivity

theorem budget_pos (hK : 0 < K) (k m p : ℕ) : 0 < budget k m p K :=
  add_pos_of_pos_of_nonneg (by unfold start; positivity)
    (mul_nonneg zero_le_two (large_nonneg hK m p))

theorem large_cost (hν : IsFreeBoundaryState betaChi ν) (hK : 0 < K)
    {F : Finset Site} {o : Site} (hf : Fits F o i) (m p : ℕ) :
    tuplePrice m p * ((F.card:ℝ)^m * (K * (amplitude ν (2^i)^2)^m)) ≤
      large K m p * charge ν i ^ m := by
  have ht := pow_le_pow_left₀ (by positivity) (volume_price hν hf) m
  have hp : 0 ≤ tuplePrice m p := by unfold tuplePrice; positivity
  rw [mul_pow,mul_pow] at ht
  exact (by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left ht (mul_nonneg hp hK.le)).trans_eq ?_)
    · exact le_of_eq (by ring)
    · unfold large; ring)

theorem small_cost (hν : IsFreeBoundaryState betaChi ν) (hK : 0 < K)
    {F : Finset Site} {o : Site} (hf : Fits F o i) (hi : i ≤ k) (m p : ℕ) :
    (F.card:ℝ)^m ≤ budget k m p K * charge ν i ^ m := by
  have hs : (F.card:ℝ)^m ≤ start k m := pow_le_pow_left₀ (by positivity)
    (hf.volume.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two hi) _) (by positivity))) _
  refine (hs.trans (le_add_of_nonneg_right
    (mul_nonneg zero_le_two (large_nonneg hK m p)))).trans ?_
  exact le_mul_of_one_le_right (budget_pos hK k m p).le (one_le_pow₀ (Charge.one_le_mass hν _))

theorem iterate (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h)
    (hm : 0 < m) (hmp : m ≤ p) (he : CanExtract m p) (hk : 0 < k) (hK : 0 < K)
    (hc : ∀ i : ℕ, cost p k * charge ν i ^ m ≤ 1/2 * charge ν (i+k) ^ m)
    (hb : ∀ i : ℕ, i+k ≤ j → ∀ o : Site, ∀ F : Finset Site, Fits F o (i+k) →
      ∀ᶠ L : Side in atTop, ∀ z : Cube L, ∀ x : Fin m → F,
        NearLeg.separated (2^i) x →
        (rotor L hh.le).read (alternatingCharge (fun a => z + project L (x a).val)) ^ 2 ≤
          K * (amplitude ν (2^(i+k)) ^ 2) ^ m)
    (i : ℕ) (hi : i ≤ j) (o : Site) (F : Finset Site) (hf : Fits F o i) :
    ∀ᶠ L : Side in atTop, ∀ D : Law (Cube L), D.dominates (rotor L hh.le) m →
      ∀ z : Cube L, D.moment (fun x => z + project L x) F m ≤ budget k m p K * charge ν i ^ m := by
  have hC := budget_pos hK k m p
  induction i using Nat.strong_induction_on generalizing o F with
  | ind i ih =>
    rcases le_or_gt k i with hki|hki
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hki
      have hu := eventually_all.mpr fun z : Fin 3 → Fin (3*2^(k+1)) =>
        ih r (by omega) (by omega) _ _ (fits_child F o r z)
      filter_upwards [hb r hi o F hf,hu,eventually_injOn F] with L hL hL' hπ D hD z
      have hz : Set.InjOn (fun x => z + project L x) F :=
        fun _ hx _ hy e => hπ hx hy (add_left_cancel e)
      refine (D.grid_bound _ hz hmp he (one_le_pow₀ one_le_two) hf.subdivision hm hD
        (by positivity) (hL z)).trans ?_
      refine (add_le_add (child_cost hC.le (hc r) _ (fun u => hL' u D hD z))
        (large_cost hν hK hf _ _)).trans ?_
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Charge.mass_pos hν _).le _)
      have h₁ : 0 ≤ start k m := by unfold start; positivity
      unfold budget
      linarith only [h₁]
    · exact Eventually.of_forall fun _ D _ z =>
        (D.trivial_bound (fun x => z + project _ x) F m).trans (small_cost hν hK hf hki.le _ _)

theorem local_second (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ j : ℕ, ∀ h : ℝ, ∀ hh : 0 < h,
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^j)) →
      ∀ᶠ L : Side in atTop, ∀ D : Law (Cube L), D.dominates (rotor L hh.le) m →
      ∀ z : Cube L, D.moment (fun x => z + project L x) (box (2*2^j)) 2 ≤
        C * charge ν j ^ 2 := by
  obtain ⟨m,p,hm,hm',hd,hmp,he⟩ := degree hδ
  obtain ⟨k,hk,hc⟩ := contraction hν hA hy hd p
  obtain ⟨a,ha,hb⟩ := periodic_bound hν hδ hA hy
  obtain ⟨K,hK,hu⟩ := hb m k hm'
  have hs := slidingConstant_pos
  have hC := budget_pos hK k m p
  refine ⟨m,hm,hm',a / Real.sqrt slidingConstant,1+budget k m p K,by positivity,
    by positivity,fun j h hh hM => ?_⟩
  have ht := iterate (j := j) hν hh (by omega : 0 < m) hmp he hk hK hc
    (fun i hi => hu i h hh (inner_level hν ha (one_le_pow₀ one_le_two)
      (Nat.pow_le_pow_right (by decide) hi) hM)) j le_rfl _ _ (Four.fits_box j)
  filter_upwards [ht] with L hL D hD z
  exact D.second _ _ hm (Charge.mass_pos hν _) (hL D hD z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap
end

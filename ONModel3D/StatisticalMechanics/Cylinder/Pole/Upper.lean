module

public import ONModel3D.StatisticalMechanics.Cylinder.Pole.Current
public import ONModel3D.StatisticalMechanics.Cylinder.Pole.Shift

/-! Upper semicontinuity of the static stiffness under field removal.
A thin box permits passage to the limit by weak convergence of current spectra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole

open Filter MeasureTheory Stiffness Stiffness.Continuity
open Stiffness.Deficit (fieldPhase)
open Stiffness.Slab (fieldStiffness)
open ExternalField (unit zeroState)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {ι : Type*} {l : Filter ι} {β ρ : ℝ}
  {ν : ι → ProbabilityMeasure (SpinConfiguration N)} {ν₀ : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {F : ι → Fin 3 → Momentum → ℂ} {F₀ : Momentum → ℂ}

private theorem current_limit (hT : T.adjoint = -T) (hν : Tendsto ν l (𝓝 ν₀))
    (hr : ∀ᶠ i in l, IsReflectionPositiveState (ν i).toMeasure)
    (hr₀ : IsReflectionPositiveState ν₀.toMeasure)
    (hF : ∀ᶠ i in l, HasSymbol (twist β (ν i) T T 0 0) 0 (F i 0))
    (hF₀ : HasSymbol (twist β ν₀ T T 0 0) 0 F₀) :
    Converges l (fun i => Ward.pairing β (ν i) T T 0 0) (Ward.pairing β ν₀ T T 0 0)
      (fun i k => (Ward.contact β (ν i) T T 0 : ℂ) - F i 0 k)
      (fun k => (Ward.contact β ν₀ T T 0 : ℂ) - F₀ k) := by
  refine ⟨?_,?_,current_density hr₀ hT hF₀,fun _ hk h0 => ?_,
    tendsto_pairing hν tendsto_const_nhds T 0⟩
  · filter_upwards [hr,hF] with i hi hFi
    exact current_density hi hT hFi
  · filter_upwards [hr,hF] with i hi hFi k hk h0
    exact current_nonneg hi hT (j := 1) (l := 2) (by decide) (by decide) (by decide) hFi hk h0
  · exact current_nonneg hr₀ hT (j := 1) (l := 2) (by decide) (by decide) (by decide) hF₀ hk h0

private theorem small_thickness (hν : Tendsto ν l (𝓝 ν₀))
    (T : SpinSpace N →L[ℝ] SpinSpace N) (β t : ℝ) (V : Set Momentum)
    (ht : 0 < t) (ht1 : 4 * t ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ t / 4 ∧
      ∀ᶠ i in l, 24 * η / Real.sin (t/2) ^ 2 * load β (ν i) T V ≤ ε := by
  have hp := tendsto_pairing hν (β₀ := β) tendsto_const_nhds T
  have hl : Tendsto (fun i => load β (ν i) T V) l (𝓝 (load β ν₀ T V)) :=
    (((hp 0 0).add (hp 1 0)).div_const _).add_const _
  let B := |load β ν₀ T V| + 1
  have hB : 0 < B := by unfold B; positivity
  have h₀ : load β ν₀ T V < B := (le_abs_self _).trans_lt (lt_add_of_pos_right _ one_pos)
  have hs : 0 < Real.sin (t/2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos ht) (by linarith [Real.two_le_pi])
  let c := 24 / Real.sin (t/2) ^ 2 * B
  have hc : 0 < c := by unfold c; positivity
  let η := min (t/4) (ε/c)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,min_le_left _ _,?_⟩
  filter_upwards [hl.eventually_le_const h₀] with i hi
  calc
    _ ≤ 24 * η / Real.sin (t/2) ^ 2 * B := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = η * c := by unfold c; ring
    _ ≤ ε := (le_div_iff₀ hc).mp (min_le_right _ _)

/-- Static values of continuous twist symbols cannot jump above the response coefficient. -/
theorem static_upper (hT : T.adjoint = -T) (hν : Tendsto ν l (𝓝 ν₀))
    (hr : ∀ᶠ i in l, IsReflectionPositiveState (ν i).toMeasure)
    (hr₀ : IsReflectionPositiveState ν₀.toMeasure)
    (hF : ∀ᶠ i in l, ∀ j : Fin 3, HasSymbol (twist β (ν i) T T j j) 0 (F i j))
    (hc : ∀ᶠ i in l, Continuous (F i 0))
    (h₀ : HasResponse β ν₀ T T ρ) (hρ : 0 ≤ ρ) {b : ℝ} (hb : ρ < b) :
    ∀ᶠ i in l, (F i 0 0).re < b := by
  let ε := (b - ρ) / 4
  have hε : 0 < ε := by unfold ε; exact div_pos (sub_pos.mpr hb) (by norm_num)
  obtain ⟨F₀,hF₀,hp⟩ := response_symbol h₀ 0
  have hconv := current_limit hT hν hr hr₀ (hF.mono fun _ hf => hf 0) hF₀
  obtain ⟨r,hr0,hrb⟩ := pole_le hp hρ hε
  let t := min (r/5) (1/4)
  have ht : 0 < t := by unfold t; positivity
  have htr : 4 * t < r := by linarith [show t ≤ r/5 from min_le_left _ _]
  have ht1 : 4 * t ≤ 1 := by linarith [show t ≤ 1/4 from min_le_right _ _]
  let V := openBox ![0,t,t] ![t,2*t,2*t]
  obtain ⟨η,hη,hηt,hcost⟩ := small_thickness hν T β t V ht ht1 hε
  let W := openBox ![0,3*t,2*t] ![η,4*t,3*t]
  have hn : W.Nonempty := openBox_nonempty (forall_three hη
    (show 3*t < 4*t by linarith) (show 2*t < 3*t by linarith))
  have hw : W ⊆ interior zone :=
    openBox_interior (forall_three (le_refl (0:ℝ)) (show 0 ≤ 3*t by positivity)
      (show 0 ≤ 2*t by positivity)) (forall_three (show η ≤ 1 by linarith) ht1
      (show 3*t ≤ 1 by linarith))
  have hbottom (k : Momentum) (hk : k ∈ W) :
      Ward.contact β ν₀ T T 0 - (ρ + ε) ≤ ((Ward.contact β ν₀ T T 0 : ℂ) - F₀ k).re := by
    have k0 : 0 < k 0 ∧ k 0 < η := hk 0
    have k1 : 3*t < k 1 ∧ k 1 < 4*t := hk 1
    have k2 : 2*t < k 2 ∧ k 2 < 3*t := hk 2
    rw [Complex.sub_re,Complex.ofReal_re]
    exact sub_le_sub_left (hrb k (ne_zero_of_coord 0 k0.1.ne')
      (forall_three (abs_lt.mpr ⟨by linarith,by linarith⟩)
        (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩))) _
  have htop : ∀ᶠ i in l, ∀ k ∈ W, ((Ward.contact β (ν i) T T 0 : ℂ) - F i 0 k).re ≤
      Ward.contact β (ν i) T T 0 + ε - (F i 0 0).re := by
    filter_upwards [hr,hF,hc,hcost] with i hi hf hci hcost' k hk
    have h := static_box hi hT (hf 0) hci (hf 1) ht ht1 hηt hk
    rw [Complex.sub_re,Complex.ofReal_re]
    unfold V at hcost'
    linarith only [h,hcost']
  have hlim := hconv.eventually_gt (isOpen_openBox _ _) hn hw hbottom htop hε
  have hcontact := tendsto_contact hν (β₀ := β) tendsto_const_nhds T 0
  filter_upwards [hlim,hcontact.eventually_lt_const (lt_add_of_pos_right _ hε)]
    with i hi hi'
  linarith only [hi,hi',show 4 * ε = b - ρ by unfold ε; ring]

theorem fieldStiffness_upper {i j : Fin N} {A : ℝ} (hN : 2 ≤ N.val) (hij : i ≠ j)
    (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β) (law : ResponseLaw N β ρ A)
    {b : ℝ} (hb : ρ < b) :
    ∀ᶠ h in 𝓝[>] 0, fieldStiffness β i j h < b := by
  have hp : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hzero := (zero_coefficients hij hβ hm law).1
  have hl := static_upper (F := curvature β i j) (basicRotation_skew i j) (field_phase_limit hN hβ i)
    (hp.mono fun _ hh => Susceptibility.Kernel.reflected hN hβ hh i) (zero_reflected hβ i)
    (hp.mono fun _ hh => curvature_symbol hN hij hβ hh)
    (hp.mono fun _ hh => continuous_curvature hN hij hβ hh 0) hzero law.nonneg hb
  exact (hp.and hl).mono fun _ h => (fieldStiffness_le_curvature hN hij hβ h.1).trans_lt h.2

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole
end

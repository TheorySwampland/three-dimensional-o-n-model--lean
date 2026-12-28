module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin.Power
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Result

/-! Choose one auxiliary free volume after fixing the translated chart.
The graph and entrance may vary after choosing the local tolerance.
Both the dyadic constant and the order of the time moment are uniform. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin

section Protection

open Filter MeasureTheory NonGaussian Bridge
open Bridge.Prediction (region observedSites mem_observedSites restrictRadii restrict_nonneg restrict_le)
open Height.Local (Intact outerRecord)
open Relative.Probe (frame lifted_points)
open Relative (duration duration_pos)
open Relative.Weak (State)
open Long.Margin (bulk bulk_pos)
open NonGaussian.Threshold (betaChi_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival}
    {M v : ℕ} {δ ρ : ℝ} {Λ : Finset Site}

local notation "Z" => region S.o (M*2^v)
local notation "A" => frame S.o v
local notation "T" => observedSites Λ (frame S.o v)
local notation "R" => restrictRadii Λ (region S.o (M*2^v))

theorem Guard.transfer (h : Guard ν M v S δ) (hM : 16 ≤ M) (hs : Z ⊆ Λ) :
    Transfer S.graph S.q S.P Z T :=
  ⟨h.inside,h.inj,h.clock,hs,fun _ hi =>
    Arrival.panel_subset hM ((mem_observedSites ..).mp hi)⟩

theorem Guard.image (h : Guard ν M v S δ) (hM : 16 ≤ M) (hs : A ⊆ Λ) :
    (T).image (fun i : ↥Λ => S.P i.val) = S.panel v := by
  rw [h.panel_eq hM]
  calc
    _ = (Relative.points T).image S.P := by
      rw [Relative.points,Finset.image_image,Function.comp_def]
    _ = _ := by rw [lifted_points hs]

theorem Guard.interior (h : Guard ν M v S δ) (hM : 16 ≤ M) (hs : Z ⊆ Λ)
    (hp : Relative.Pristine ν R T) :
    Weak.Interior ν (State.ofGraph S.graph S.q S.P) A δ := by
  refine Mark.interior_of_lower (Mark.weaken_approx h.strong h.upper)
    (fun _ hx => h.clock _ (Arrival.panel_subset hM hx)) ?_
  intro x hx y hy
  let i : ↥Λ := ⟨x,hs (Arrival.panel_subset hM hx)⟩
  let j : ↥Λ := ⟨y,hs (Arrival.panel_subset hM hy)⟩
  have hi : i ∈ T := (mem_observedSites ..).mpr hx
  have hj : j ∈ T := (mem_observedSites ..).mpr hy
  exact (hp.lower i hi j hj).trans ((h.transfer hM hs).response hi hj)

theorem quiet_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν)
    (hq : Long.Profile.Quiet ν P) (hρ : 0 ≤ ρ) (hu : ρ < 3) (k : ℕ) :
    ∃ (b : ℕ) (C : ℝ), 0 < C ∧ ∀ d > b+1, 16 ≤ (2:ℕ)^d ∧
      ∀ᶠ v : ℕ in atTop, P v → outerRecord ν v → ∃ δ : ℝ, 0 < δ ∧
        ∀ S : Arrival, Guard ν (2^d) v S δ →
          Weak.Interior ν (State.ofGraph S.graph S.q S.P) (frame S.o v) δ ∧
          ∀ t : ℝ, 1 ≤ t → (↑(2^(d-b):ℕ):ℝ) ≤ t^(k+1) →
            Control S.graph S.q (S.panel v) (2^(d-(b+1))) ∧
            (↑(2^(d-(b+1)):ℕ):ℝ) * Chain.damage S.graph (S.panel v) (S.panel v)
              (duration ν ρ v) S.q ≤ (4+C) * t * Chain.mag S.graph 1 (S.panel v) := by
  obtain ⟨B,hB⟩ := Prediction.shrink hν
  obtain ⟨b,hb⟩ := Long.Margin.quiet_on hν hq hB
  obtain ⟨C,hC,hm⟩ := Chain.window_moment hν hρ hu 5 (k+1)
  obtain ⟨a,ha,hlo⟩ := Long.Margin.lower hν
  refine ⟨b,C,hC,fun d hd => ?_⟩
  obtain ⟨hwide,hquiet⟩ := hb d (by omega)
  have hM : 16 ≤ (2:ℕ)^d := by have := hB.1; omega
  let n : ℕ := 2^(d-(b+1))
  have hn : 2 ≤ n :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1 ≤ d-(b+1))
  have he : (2:ℕ)^(d-b) = 2*n := by
    rw [show d-b = d-(b+1)+1 by omega,pow_succ']
  refine ⟨hM,?_⟩
  filter_upwards [hlo,hquiet] with v hl hqv hP hr
  obtain ⟨ε,hε,hallow⟩ := allowance n (duration ν ρ v) (mul_pos ha (bulk_pos hν v))
  obtain ⟨δ,hδ,hupper⟩ := upper hν v hε
  refine ⟨δ,hδ,fun S h => ?_⟩
  let U := region S.o (2^d*2^v)
  obtain ⟨Ω,hΩ,h0,hz,hmag,hprobe⟩ := ((hqv hP hr S.o).and
    ((eventually_ge_atTop ({0} : Finset Site)).and
      ((eventually_ge_atTop U).and (hupper hM h)))).exists
  let Q := restrictRadii Ω U
  have hi : Intact Q S.o (2^d*2^v) :=
    ⟨h0 (Finset.mem_singleton_self _),hz,restrict_nonneg _ _,restrict_le _ _,
      fun _ hx => ite_eq_left hx⟩
  obtain ⟨hs,hpr⟩ := hi.frame hB hν hwide
  have hD := lifted_points hs
  have hfull := Long.Margin.one_pristine hpr hi.upper
  have hmass := hl hr hD hfull
  have hw := hm hi.origin (by exact zero_le_one) le_rfl hfull hD le_rfl
  have hf := hΩ Q hi
  rw [he] at hf
  refine ⟨h.interior hM hz hpr,fun t ht hk => ?_⟩
  rw [he] at hk
  have hdirect := hf.direct le_rfl (duration_pos hν ρ v) ht hk hC.le hw
  have htr := h.transfer hM hz
  have hlower := htr.mag
  have hmark := htr.probe h.nonneg
  have hpair := htr.paired n
  rw [h.image hM hs] at hlower hmark hpair
  exact compare hf hn hallow hmass h.nonneg h.upper (duration_pos hν ρ v)
    ht hC.le hlower hmark hpair hmag hprobe hdirect

end Protection

section Price

open Filter MeasureTheory NonGaussian Bridge
open Height.Local (outerRecord)
open Relative (duration duration_pos)
open Relative.Probe (frame base)
open Relative.Weak (State)
open Long.Margin (bulk cutoff)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ γ C : ℝ}

theorem adjust {b d : ℕ} (hd : b < d) {x V y : ℝ} (hC : 0 ≤ C) (hv : V ≤ ceiling*x)
    (h : (↑(2^(d-b):ℕ):ℝ) * y ≤ (100+2*C) * cutoff γ d * V) :
    y ≤ ((100+2*C)*ceiling*(2:ℝ)^b)*(2:ℝ)^(-γ*d)*x := by
  have ht : 0 < cutoff γ d := by unfold cutoff; positivity
  refine ((le_div_iff₀' (by positivity : 0 < (↑(2^(d-b):ℕ):ℝ))).mpr h).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ (100+2*C) * cutoff γ d)) (by positivity)).trans_eq ?_
  calc
    _ = (100+2*C)*ceiling*(cutoff γ d / (↑(2^(d-b):ℕ):ℝ))*x := by ring
    _ = _ := by rw [Long.Margin.scaled γ hd]; ring

theorem price_after_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν)
    (hq : Long.Profile.Quiet ν P) (hρ : 0 ≤ ρ) (hu : ρ < 3) (hg : γ < 1) :
    ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ d > b,
      ∀ᶠ v : ℕ in atTop, P v → outerRecord ν v → Estimate ν ρ γ C d v := by
  obtain ⟨k,hk⟩ := Long.Margin.order hg
  obtain ⟨b,U,hU,hb⟩ := quiet_on hν hq hρ hu k
  obtain ⟨W,hW,hw⟩ := window_moment hν hρ hu 5 (k+1)
  let C := max U W
  have hC : 0 < C := hU.trans_le (le_max_left ..)
  have hc := ceiling_pos
  refine ⟨(100+2*(8+C))*ceiling*(2:ℝ)^(b+1),b+1,by positivity,fun d hd => ?_⟩
  obtain ⟨hM,h⟩ := hb d hd
  obtain ⟨ht,hn⟩ := hk d b
  filter_upwards [h] with v hv hP hr
  obtain ⟨δ,hδ,hh⟩ := hv hP hr
  obtain ⟨ε,hε,he⟩ := hw v
  let r := boxSum ν (2^v) / (↑(2^v:ℕ):ℝ)^3
  have hr' : 0 < r := div_pos (Threshold.boxSum_pos hν _) (by positivity)
  let η := min δ (min ε r)
  have hη : 0 < η := lt_min hδ (lt_min hε hr')
  refine ⟨η,hη,fun S hs => ?_⟩
  have hsub := Arrival.panel_subset (S := S) (v := v) hM
  have hi : Set.InjOn S.P (frame S.o v) :=
    fun _ hx _ hy => hs.inj (hsub hx) (hsub hy)
  have hm := mag_upper hν hi (q := 1) (fun _ _ => rfl) hs.strong
    ((min_le_right δ (min ε r)).trans (min_le_right ε r)) (hs.panel_eq hM)
  obtain ⟨hpr,hctrl⟩ := hh S (hs.mono hη (min_le_left ..))
  obtain ⟨hgo,hpay⟩ := hctrl _ ht hn
  have hI : Weak.Interior ν (State.ofGraph S.graph S.q S.P) (frame S.o v) ε :=
    ⟨Mark.weaken_approx (hs.strong.mono hη ((min_le_right δ (min ε r)).trans
      (min_le_left ε r))) hs.upper,hpr.lower⟩
  have htime := he S.graph S.loc S.P (o := base S.o v) hs.nonneg hs.upper
    (fun _ hx => hs.right _ (hsub hx)) (fun _ hx => hs.clock _ (hsub hx))
    hI (hs.panel_eq hM) le_rfl
  have hpay' := hpay.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add (le_refl (4:ℝ)) (le_max_left U W)) (zero_le_one.trans ht))
      (Chain.mag_nonneg ..))
  have htime' := htime.trans (mul_le_mul_of_nonneg_right (le_max_right U W) (Chain.mag_nonneg ..))
  have hcost := hgo.harmed (duration_pos hν ρ v) ht (hk d (b+1)).2 hC.le hpay' htime' S.a
  rw [mul_assoc ((100+2*(8+C))*cutoff γ d)] at hcost
  unfold Arrival.Small Arrival.loss Arrival.fine
  rw [total_harm _ hs.nonneg hs.upper _ _ (duration_pos hν ρ v)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (_ * (2:ℝ)^(-γ*d))]
  refine adjust hd (by positivity) ?_ hcost
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hm (Chain.row_nonneg ..)

end Price

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin

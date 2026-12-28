module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Loop
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Chart

/-! The strict limiting inequalities imply the two graph caps after
all windows have been fixed. Thus the periodic correction need only
vanish along the selected sequence of scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival

open MeasureTheory Filter NonGaussian Bridge
open Long.Cone
open Long.Cone.State (Window place potential green)
open Height.Wave (Space)
open scoped ENNReal Topology
open Threshold (axial)
open Long.Cone.Full (unit height height_pos shift Covers axial_pos lowerRead upperRead
  unit_height target)

section
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n M B : ℕ} {S : Arrival} {l J α : ℝ}
  {ω κ ζ κ' : Space → ℝ} {p : Space} {T : Finset Site} {c : Site → Space} {g : Site → ℝ}

/-- All loops have the required coefficient. -/
structure Placed (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (l : ℝ)
    (ζ : Space → ℝ) (T : Finset Site) (c : Site → Space) : Prop where
  ready : S.Ready 16 n
  bounds : S.Bounds ν n
  centre : ∀ i ∈ T, ‖c i‖ ≤ 7
  loops : ∀ i ∈ T, Local S ν n l (shift (c i) ζ)

/-- The normalised deficits of all centres at one site. -/
def burden (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (l m : ℝ)
    (ω κ ζ : Space → ℝ) (T : Finset Site) (c : Site → Space) (g : Site → ℝ) (x : S.I) : ℝ :=
  (∑ i ∈ T, g i * (shift (c i) ω (place n S.o (S.loc x)) *
    deficit S ν n l (height ν n m) (shift (c i) κ) (shift (c i) ζ) x)) / height ν n m

theorem burden_mem (h : Capped ν n κ' α J) (hJ : 0 < J) (hP : Placed S ν n l ζ T c) (hc : Covers ω κ κ')
    (hω : Window ω 1) (hκ : Window κ 1) (hg : ∀ i ∈ T, 0 ≤ g i)
    (hs : ∀ x, ∑ i ∈ T, g i * shift (c i) ω x ≤ 1) (x : S.I) :
    0 ≤ burden S ν n l J ω κ ζ T c g x ∧ burden S ν n l J ω κ ζ T c g x ≤ 1 := by
  have hH := height_pos h.free n hJ
  have hd (i : Site) (hi : i ∈ T) (hx : shift (c i) ω (place n S.o (S.loc x)) ≠ 0) :=
    (hP.loops i hi).deficit_mem (κ := shift (c i) κ) (fun _ => hκ.nonneg _)
      (h.pairs hc hP.ready hP.bounds hω hκ (hP.centre i hi) x hx)
  constructor
  · refine div_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hg i hi) ?_) hH.le
    by_cases hx : shift (c i) ω (place n S.o (S.loc x)) = 0
    · rw [hx,zero_mul]
    · exact mul_nonneg (hω.nonneg _) (hd i hi hx).1
  · rw [burden,div_le_one hH]
    calc
      _ ≤ ∑ i ∈ T, g i * shift (c i) ω (place n S.o (S.loc x)) * height ν n J := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hg i hi)
        by_cases hx : shift (c i) ω (place n S.o (S.loc x)) = 0
        · rw [hx,zero_mul,zero_mul]
        · exact mul_le_mul_of_nonneg_left (hd i hi hx).2 (hω.nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left hH.le (hs _)

end

section
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {S : Arrival} {l a m : ℝ}
  {ω κ ζ κ' : Space → ℝ} {T : Finset Site} {c : Site → Space} {g : Site → ℝ}

theorem lowerRead_div (l : ℝ) (ω ζ : Space → ℝ) :
    lowerRead (reading S ν n) l ω ζ = lowerRead (gather S ν n) l ω ζ / S.row n := by
  simp only [lowerRead,reading_eq]
  ring

theorem upperRead_div (l : ℝ) (ω κ ζ : Space → ℝ) :
    upperRead (reading S ν n) l ω κ ζ = upperRead (gather S ν n) l ω κ ζ / S.row n := by
  simp only [upperRead,reading_eq]
  ring

theorem balance (h : Capped ν n κ' a m) (ha : 0 ≤ a) (hm : 0 < m) (hP : Placed S ν n l ζ T c)
    (hc : Covers ω κ κ') (hω : Window ω 1) (hκ : Window κ 1) (hg : ∀ i ∈ T, 0 ≤ g i)
     (hr : 0 < S.row n) :
    ∑ i ∈ T, g i * lowerRead (reading S ν n) l (shift (c i) ω) (shift (c i) ζ) ≤
      4*a/m * ∑ i ∈ T, g i * upperRead (reading S ν n) l (shift (c i) ω) (shift (c i) κ) (shift (c i) ζ) +
        (∑ x, burden S ν n l m ω κ ζ T c g x * response S.graph S.q S.a x) / S.row n := by
  have hH := height_pos h.free n hm
  have hs (i : Site) (hi : i ∈ T) := (hP.loops i hi).step (κ := shift (c i) κ) (ω := shift (c i) ω)
    (f := a*(((2:ℝ)^n)^3 * axial ν (2^n))) (M := height ν n m) (fun _ => hκ.nonneg _) (fun _ => hω.nonneg _)
    (mul_nonneg ha (mul_nonneg (by positivity) (axial_pos h.free _).le)) hH.le
    (fun x hx => h.pairs hc hP.ready hP.bounds hω hκ (hP.centre i hi) x hx) (fun x hx => h.legs hc hP.ready hP.bounds hω hκ (hP.centre i hi) x hx)
  let D (i : Site) := ∑ x : S.I, shift (c i) ω (place n S.o (S.loc x)) *
    deficit S ν n l (height ν n m) (shift (c i) κ) (shift (c i) ζ) x * response S.graph S.q S.a x
  have ht := Finset.sum_le_sum fun i (hi : i ∈ T) => mul_le_mul_of_nonneg_left (hs i hi) (hg i hi)
  have hb : ∑ x, burden S ν n l m ω κ ζ T c g x * response S.graph S.q S.a x =
      (∑ i ∈ T, g i * D i) / height ν n m := by
    simp only [burden,D,div_mul_eq_mul_div,Finset.sum_mul,Finset.mul_sum]
    rw [← Finset.sum_div,Finset.sum_comm]
    exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring)
  rw [hb]
  simp only [lowerRead_div,upperRead_div,mul_div_assoc']
  rw [← Finset.sum_div,← Finset.sum_div,mul_div_assoc',← add_div]
  refine div_le_div_of_nonneg_right ?_ hr.le
  refine le_of_mul_le_mul_left ?_ hH
  have e₁ : height ν n m * ∑ i ∈ T, g i * lowerRead (gather S ν n) l (shift (c i) ω) (shift (c i) ζ) =
      ∑ i ∈ T, g i * (height ν n m * lowerRead (gather S ν n) l (shift (c i) ω) (shift (c i) ζ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  have e₂ : height ν n m * (4*a/m * (∑ i ∈ T, g i * upperRead (gather S ν n) l (shift (c i) ω)
      (shift (c i) κ) (shift (c i) ζ)) + (∑ i ∈ T, g i * D i) / height ν n m) =
        ∑ i ∈ T, g i * (4*a/m * height ν n m * upperRead (gather S ν n) l (shift (c i) ω)
          (shift (c i) κ) (shift (c i) ζ) + D i) := by
    rw [mul_add,mul_div_cancel₀ _ hH.ne']
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => by ring)
  rw [e₁,e₂,← unit_height n hm.ne']
  exact ht

/-- The total weight of the deficits in units of the volume. -/
theorem burden_sum (h : Capped ν n κ' a m) (hm : 0 < m) (hP : Placed S ν n l ζ T c)
    (hω : Window ω 1) (hκ : Window κ 1) (hg : ∀ i ∈ T, 0 ≤ g i) :
    ∑ x, burden S ν n l m ω κ ζ T c g x ≤ (∑ i ∈ T, g i *
      ((∑ x : S.I, shift (c i) ω (place n S.o (S.loc x))) / ((2:ℝ)^n)^3 -
        2/m * (between S ν n [shift (c i) ω] (shift (c i) κ) (shift (c i) κ) /
            (((2:ℝ)^n)^6 * axial ν (2^n)) -
          2*l*(between S ν n [shift (c i) ω,shift (c i) ζ] (shift (c i) κ) (shift (c i) κ) /
            (((2:ℝ)^n)^6 * axial ν (2^n)))))) * ((2:ℝ)^n)^3 := by
  have hH := height_pos h.free n hm
  have hA := axial_pos h.free (2^n)
  have hB := Qualification.amplitude_pos h.free (2^n)
  have he : ∑ x, burden S ν n l m ω κ ζ T c g x = (∑ i ∈ T, g i * ∑ x : S.I,
      shift (c i) ω (place n S.o (S.loc x)) *
        deficit S ν n l (height ν n m) (shift (c i) κ) (shift (c i) ζ) x) / height ν n m := by
    simp only [burden,Finset.mul_sum]
    rw [← Finset.sum_div,Finset.sum_comm]
  rw [he,div_le_iff₀ hH,mul_assoc,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (((hP.loops i hi).average (κ := shift (c i) κ) (ω := shift (c i) ω)
    (fun _ => hκ.nonneg _) (fun _ => hω.nonneg _) _).trans_eq ?_) (hg i hi)
  rw [unit,height]
  field_simp

end

section
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : ℕ → ℕ} {M : ℕ}
  {𝒰 : Filter ℕ} {S : ℕ → Arrival} {h₀ k : Measure Space} {U : Space → ℝ} {φ ζ : Space → ℝ}

theorem square [𝒰.NeBot] (hS : ∀ i, (S i).Ready M (v i)) (hE : Ended ν v 𝒰 S h₀)
    (hC : Carried ν v 𝒰 S U k) (hφ : Window φ 8) (hζ : Window ζ 8) :
    0 ≤ target h₀ k U [] φ - 2*target h₀ k U [ζ] φ + target h₀ k U [ζ,ζ] φ := by
  have h₁ := hC.2 [ζ] φ (List.cons_ne_nil _ _) (by simpa using hζ) hφ
  have h₂ := hC.2 [ζ,ζ] φ (List.cons_ne_nil _ _) (by simpa using hζ) hφ
  refine ge_of_tendsto (((hE.2 φ hφ).sub (h₁.const_mul 2)).add h₂) (.of_forall fun i => ?_)
  have hi (L : List (Space → ℝ)) (b : (S i).I) : Integrable (fun t : History (S i).I =>
      clocks (S i) ν (v i) L (t 0)) (Marked.law (S i).graph (S i).q (S i).a b) :=
    Chain.integrable_end _ (hS i).nonneg _ b (continuous_clocks (S i) ν (v i) L)
  have he : reading (S i) ν (v i) [] φ - 2*reading (S i) ν (v i) [ζ] φ + reading (S i) ν (v i) [ζ,ζ] φ =
      (∑ b, φ (place (v i) (S i).o ((S i).loc b)) * ∫ t, (1 - tick (S i) ν (v i) ζ (t 0))^2
        ∂Marked.law (S i).graph (S i).q (S i).a b) / (S i).row (v i) := by
    simp only [reading]
    rw [mul_div_assoc',← sub_div,← add_div,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine congrArg (· / _) (Finset.sum_congr rfl fun b _ => ?_)
    have hs : ∫ t, (1 - tick (S i) ν (v i) ζ (t 0))^2 ∂Marked.law (S i).graph (S i).q (S i).a b =
        (∫ t, clocks (S i) ν (v i) [] (t 0) ∂Marked.law (S i).graph (S i).q (S i).a b) -
          2*(∫ t, clocks (S i) ν (v i) [ζ] (t 0) ∂Marked.law (S i).graph (S i).q (S i).a b) +
            ∫ t, clocks (S i) ν (v i) [ζ,ζ] (t 0) ∂Marked.law (S i).graph (S i).q (S i).a b := by
      have e₁ := integral_sub (hi [] b) ((hi [ζ] b).const_mul 2)
      have e₂ := integral_add ((hi [] b).sub ((hi [ζ] b).const_mul 2)) (hi [ζ,ζ] b)
      simp only [Pi.sub_apply] at e₂
      rw [← integral_const_mul,← e₁,← e₂]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [clocks_cons,clocks_nil]
      ring
    rw [hs]
    ring
  change 0 ≤ reading (S i) ν (v i) [] φ - 2*reading (S i) ν (v i) [ζ] φ + reading (S i) ν (v i) [ζ,ζ] φ
  rw [he]
  exact div_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg (hφ.nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)) (hS i).row_pos.le

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival
end

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival

open MeasureTheory Filter NonGaussian Bridge
open Long.Cone
open Long.Cone.State (Window place potential green)
open Height.Wave (Space)
open scoped ENNReal Topology
open Threshold (axial)
open Long.Cone.Full (shift height unit
  pair_cap axial_pos shift_seven amplitude_zero target lowerRead upperRead joined Frame Free)
open Harmonic (Limit.Joint)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η l J α ε ρ : ℝ} {v : ℕ → ℕ} {M n : ℕ}
  {𝒰 : Filter ℕ} {S : ℕ → Arrival} {h₀ k : Measure Space} {U : Space → ℝ}
  {ω κ ζ κ' κ'' φ : Space → ℝ} {T : Finset Site} {c : Site → Space} {g : Site → ℝ}

theorem caps (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η)
    (h𝒰 : 𝒰 ≤ atTop) (hF : Free ν v 𝒰 U α)
    (hD : Frame ν v U α l J ρ ω κ ζ κ' κ'' T c g) :
    ∀ᶠ i in 𝒰, Capped ν (v i) κ' (J/α) (2*J^2/α) := by
  obtain ⟨a,ha,ha'⟩ := exists_between hD.leg
  obtain ⟨m,hm,hm'⟩ := exists_between ((div_lt_iff₀ hD.mass).mpr hD.pair)
  have hf := (factor_limit.comp h.grows).mono_left h𝒰
  have ha₁ := (hf.mul_const a).eventually_le_const (show 1*a < J/α by rw [one_mul]; exact ha')
  have hm₁ := (hf.mul_const m).eventually_le_const
    (show 1*m < 2*J^2/α by rw [one_mul]; exact hm')
  have hleg := (Full.leg_cap h hη hD.wide (by norm_num) ha).filter_mono h𝒰
  have hpair := pair_cap h h𝒰 hF (hD.terminal.widen (by norm_num)) hD.mass hD.wide.nonneg
    hD.wider hD.second ((div_lt_iff₀ hD.mass).mp hm)
  filter_upwards [hleg,hpair,ha₁,hm₁] with i hl hp ha₂ hm₂
  refine ⟨h.free,hD.wide,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left hl (factor_pos _).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha₂ (mul_nonneg (by positivity) (axial_pos h.free _).le)
  · refine (mul_le_mul_of_nonneg_left hp (factor_pos _).le).trans ?_
    rw [← mul_assoc,height]
    exact mul_le_mul_of_nonneg_right hm₂ (mul_nonneg
      (mul_nonneg (by positivity) (axial_pos h.free _).le) (Qualification.amplitude_pos h.free _).le)

theorem local_eventually (h : Limit.Joint ν η atTop v) (hS : ∀ i, (S i).Ready M (v i))
    (hM : 16 ≤ M) (hl : 1/2 ≤ l) (hφ : Window φ 8) (hp : 0 < ∫ x, φ x) :
    ∀ᶠ i in atTop, Local (S i) ν (v i) l φ := by
  have ha := ((amplitude_zero h.free).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).comp h.grows
  filter_upwards [(Retain.Local.riemann_box h.grows hS hM hφ (by norm_num)).eventually_const_lt (half_lt_self hp),
    ha.eventually_lt_const (show 0 < (∫ x, φ x)/4 by positivity)] with i h₁ h₂
  have hA := Qualification.amplitude_pos h.free (2^(v i))
  refine ⟨h.free,(hS i).nonneg,(hS i).upper,hl,hφ.nonneg,?_⟩
  have ht : 2 ≤ total (S i) ν (v i) φ := by
    rw [total,unit,← div_div,le_div_iff₀ hA]
    change Qualification.amplitude ν (2^(v i)) < _ at h₂
    linarith only [h₁,h₂]
  nlinarith only [ht,hl]

theorem burden_panel {m : ℝ} {S : Arrival} {n : ℕ} (hω : Window ω 1) (hc : ∀ i ∈ T, ‖c i‖ ≤ 7) (x : S.I)
    (hx : burden S ν n l m ω κ ζ T c g x ≠ 0) : x ∈ S.panel n := by
  have hs : ∃ i ∈ T, shift (c i) ω (place n S.o (S.loc x)) ≠ 0 := by
    by_contra! hn
    refine hx ?_
    rw [burden,Finset.sum_eq_zero fun i hi => by rw [hn i hi,zero_mul,mul_zero],zero_div]
  obtain ⟨i,hi,hs⟩ := hs
  exact on_window (shift_seven hω hc hi) x hs

theorem pass (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (hα : 0 < α) (hM : 16 ≤ M)
    [𝒰.NeBot] (h𝒰 : 𝒰 ≤ atTop) (hS : ∀ i, (S i).Ready M (v i))
    (hX : ∀ᶠ i in 𝒰, (S i).Bounds ν (v i)) (hE : Ended ν v 𝒰 S h₀)
    (hC : Carried ν v 𝒰 S U k) (hF : Free ν v 𝒰 U α) (hI : Inner ν v 𝒰 S U α) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {l J : ℝ} {ω κ ζ κ' κ'' : Space → ℝ} {T : Finset Site} {c : Site → Space}
      {g : Site → ℝ}, Frame ν v U α l J ρ ω κ ζ κ' κ'' T c g →
        ∑ i ∈ T, g i * lowerRead (target h₀ k U) l (shift (c i) ω) (shift (c i) ζ) ≤
          2/J * ∑ i ∈ T, g i * upperRead (target h₀ k U) l (shift (c i) ω) (shift (c i) κ)
            (shift (c i) ζ) + ε := by
  obtain ⟨ρ,hρ,hthin⟩ := thin h hη hM hε
  refine ⟨ρ,hρ,fun {l J ω κ ζ κ' κ'' T c g} hD => ?_⟩
  have hJ := hD.size
  have hm : 0 < 2*J^2/α := by positivity
  have hw {i : Site} (hi : i ∈ T) := shift_seven hD.terminal hD.centre hi
  have hk {i : Site} (hi : i ∈ T) := shift_seven hD.short hD.centre hi
  have hz {i : Site} (hi : i ∈ T) := shift_seven hD.loops hD.centre hi
  have hzp (i : Site) : 0 < ∫ x, shift (c i) ζ x := by
    refine hD.clock.trans_eq ?_
    exact (integral_sub_right_eq_self ζ (c i)).symm
  have hread {i : Site} (L : List (Space → ℝ)) (f : Space → ℝ) (hL : ∀ φ ∈ L, Window φ 8) (hf : Window f 8) :
      Tendsto (fun i => reading (S i) ν (v i) L f) 𝒰 (𝓝 (target h₀ k U L f)) := by
    cases L with
    | nil => exact hE.2 f hf
    | cons φ L => exact hC.2 (φ :: L) f (List.cons_ne_nil _ _) hL hf
  have hlow : Tendsto (fun j => ∑ i ∈ T, g i * lowerRead (reading (S j) ν (v j)) l (shift (c i) ω) (shift (c i) ζ))
      𝒰 (𝓝 (∑ i ∈ T, g i * lowerRead (target h₀ k U) l (shift (c i) ω) (shift (c i) ζ))) := by
    refine tendsto_finsetSum _ fun i hi => Tendsto.const_mul _ ?_
    have hr (L : List (Space → ℝ)) (hL : ∀ φ ∈ L, φ = shift (c i) ζ) :=
      hread (i := i) L (shift (c i) ω) (fun φ hφ => (hL φ hφ).symm ▸ hz hi) (hw hi)
    exact (((hr [] (by simp)).sub ((hr [_] (by simp)).const_mul _)).add ((hr [_,_] (by simp)).const_mul _)).sub
      ((hr [_,_,_] (by simp)).const_mul _)
  have hupp : Tendsto (fun j => ∑ i ∈ T, g i * upperRead (reading (S j) ν (v j)) l (shift (c i) ω)
      (shift (c i) κ) (shift (c i) ζ)) 𝒰 (𝓝 (∑ i ∈ T, g i * upperRead (target h₀ k U) l (shift (c i) ω)
        (shift (c i) κ) (shift (c i) ζ))) := by
    refine tendsto_finsetSum _ fun i hi => Tendsto.const_mul _ ?_
    have hr (L : List (Space → ℝ)) (hL : ∀ φ ∈ L, φ = shift (c i) ω ∨ φ = shift (c i) ζ) :=
      hread (i := i) L (shift (c i) κ) (fun φ hφ => by
        rcases hL φ hφ with rfl | rfl
        · exact hw hi
        · exact hz hi) (hk hi)
    exact (((hr [_] (by simp)).const_mul _).sub ((hr [_,_] (by simp)).const_mul _)).add
      ((hr [_,_,_] (by simp)).const_mul _)
  have hweight : Tendsto (fun j => ∑ i ∈ T, g i * ((∑ x : (S j).I,
      shift (c i) ω (place (v j) (S j).o ((S j).loc x))) / ((2:ℝ)^(v j))^3 - 2/(2*J^2/α) *
        (between (S j) ν (v j) [shift (c i) ω] (shift (c i) κ) (shift (c i) κ) /
          (((2:ℝ)^(v j))^6 * axial ν (2^(v j))) -
          2*l*(between (S j) ν (v j) [shift (c i) ω,shift (c i) ζ] (shift (c i) κ) (shift (c i) κ) /
            (((2:ℝ)^(v j))^6 * axial ν (2^(v j))))))) 𝒰
      (𝓝 (∑ i ∈ T, g i * ((∫ x, shift (c i) ω x) - 2/(2*J^2/α) *
        (joined U α [shift (c i) ω] (shift (c i) κ) (shift (c i) κ) -
          2*l*joined U α [shift (c i) ω,shift (c i) ζ] (shift (c i) κ) (shift (c i) κ))))) := by
    refine tendsto_finsetSum _ fun i hi => Tendsto.const_mul _ ?_
    refine ((Retain.Local.riemann_box h.grows hS hM (hw hi) (by norm_num)).mono_left h𝒰).sub (Tendsto.const_mul _ ?_)
    refine (hI [shift (c i) ω] _ _ (List.cons_ne_nil _ _) (by simp) (by simpa using hw hi) (hk hi) (hk hi)).sub
      (Tendsto.const_mul _ ?_)
    exact hI [shift (c i) ω,shift (c i) ζ] _ _ (List.cons_ne_nil _ _) (by simp)
      (by simpa using ⟨hw hi,hz hi⟩) (hk hi) (hk hi)
  have hloop : ∀ᶠ j in 𝒰, ∀ i ∈ T, Local (S j) ν (v j) l (shift (c i) ζ) :=
    (T.eventually_all (l := atTop)).mpr (fun i hi =>
      local_eventually h hS hM hD.rate (hz hi) (hzp i)) |>.filter_mono h𝒰
  have hall := caps h hη h𝒰 hF hD
  refine le_of_tendsto_of_tendsto hlow ((hupp.const_mul (2/J)).add_const ε) ?_
  filter_upwards [hloop,hall,hweight.eventually_lt_const hD.thin,hthin.filter_mono h𝒰,hX] with j h₁ hcap h₄ h₅ hx
  have hP : Placed (S j) ν (v j) l ζ T c := ⟨(hS j).mono hM,hx,hD.centre,h₁⟩
  have hb := balance hcap (by positivity) hm hP hD.first hD.terminal hD.short hD.weight
    (hS j).row_pos
  have hmem := burden_mem hcap hm hP hD.first hD.terminal hD.short hD.weight
    hD.cover
  have hs := burden_sum hcap hm hP hD.terminal hD.short hD.weight
  have ht := h₅ (S j) (hS j) hx _ (fun x => (hmem x).1) (fun x => (hmem x).2)
    (burden_panel hD.terminal hD.centre) (hs.trans (mul_le_mul_of_nonneg_right h₄.le (by positivity)))
  have he : 4*(J/α)/(2*J^2/α) = 2/J := by field_simp; norm_num
  rw [he] at hb
  exact hb.trans (add_le_add_right ((div_le_iff₀ (hS j).row_pos).mpr ht) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival
end

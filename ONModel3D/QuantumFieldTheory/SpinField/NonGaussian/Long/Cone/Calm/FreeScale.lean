module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Cost

/-! One arrival state read at two scales. All units of the larger scale are at most a constant factor larger in volume and smaller in the two axial values, so the calm of the marked time at the larger scale gives the calm at the smaller one, with larger windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory Filter QFTInfra.Foundation
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window Arrival place)
open Qualification (amplitude amplitude_pos)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial axial_pos axial_antitone)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal Topology

section
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {σ σ' : I → ℝ≥0∞} {q : I → ℝ} {Φ : I → Reading I} {K : Type*} {m m' : K → I → ℝ≥0∞} {c s : ℝ≥0∞}

/-- Every mark costs one factor. -/
theorem walk_rate (hq : 0 ≤ q) (hΦ : ∀ u, Measurable (Φ u)) (l : List K) (h : ∀ k ∈ l, ∀ y, m k y ≤ c * m' k y) (u : I) :
    walk g (l.map m) Φ u q ≤ c^l.length * walk g (l.map m') Φ u q := by
  induction l generalizing u q with
  | nil => simp
  | cons k l ih =>
    have hw := measurable_walk g (l.map m') hΦ
    rw [List.map_cons,List.map_cons,walk_cons,walk_cons,List.length_cons]
    refine (hop_mono g (ψ := fun y => c * m' k y) (h k List.mem_cons_self) hq
      (fun y r hr _ => ih hr (fun j hj => h j (List.mem_cons_of_mem _ hj)) y) u).trans (le_of_eq ?_)
    rw [congrFun (hop_scale g (fun y => c * m' k y) hw (c^l.length) u) q,pow_succ,mul_assoc]
    congr 1
    simp only [hop,mul_assoc,Finset.mul_sum]

theorem mass_rate (hq : 0 ≤ q) (hΦ : ∀ u, Measurable (Φ u)) (hσ : ∀ a, σ a ≤ s * σ' a) (l : List K)
    (h : ∀ k ∈ l, ∀ y, m k y ≤ c * m' k y) :
    Order.mass g σ (l.map m) Φ q ≤ s * c^l.length * Order.mass g σ' (l.map m') Φ q := by
  rw [Order.mass,Order.mass,← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  rw [start,start,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  exact (mul_le_mul' (hσ a) (walk_rate g hq (measurable_stage g hΦ) l h a)).trans_eq (by ring)
end

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f h φ κ : Space → ℝ} {ρ : ℝ} {k v : ℕ} {S : Arrival}

/-- The same state with another active vertex. -/
@[reducible] def seat (S : Arrival) (a : ↥S.box) : Arrival := ⟨S.box,S.o,a,S.q⟩

/-- A window in the unit of a scale which is larger by the factor 2^k. -/
def shrink (k : ℕ) (f : Space → ℝ) (x : Space) : ℝ := f ((2:ℝ)^k • x)

theorem shrink_window (hf : Window f ρ) (k : ℕ) : Window (shrink k f) (ρ/2^k) :=
  ⟨hf.continuous.comp (continuous_const_smul _),fun x => hf.nonneg _,fun x hx => hf.outside _ (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    rwa [div_lt_iff₀' (by positivity)] at hx)⟩

theorem place_shift (k v : ℕ) (o x : Site) : (2:ℝ)^k • place (v+k) o x = place v o x := by
  rw [place,place,smul_smul]
  congr 1
  rw [pow_add]
  field_simp

theorem raw_shift (hν : IsFreeBoundaryState betaChi ν) (hq : 0 ≤ S.q) (a : ↥S.box) (f : Space → ℝ) :
    (medium hν v S hq).raw f = (medium hν (v+k) (seat S a) hq).raw (shrink k f) := by
  funext x
  change ENNReal.ofReal (f (place v S.o x.val)) = ENNReal.ofReal (f ((2:ℝ)^k • place (v+k) S.o x.val))
  rw [place_shift]

theorem units_shift (hν : IsFreeBoundaryState betaChi ν) (k v : ℕ) :
    axial ν (2^(v+k)) ≤ axial ν (2^v) ∧ amplitude ν (2^(v+k)) ≤ amplitude ν (2^v) :=
  ⟨axial_antitone hν (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right v k)),
    Bridge.Chain.Adaptive.amplitude_anti hν (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right v k))⟩

/-- A quotient by smaller units is at most a power of the ratio times the quotient by the larger units. -/
theorem unit_ratio {x V B u w : ℝ} (hx : 0 ≤ x) (hV : 0 < V) (hB : 0 < B) (hw : 0 < w) (h : w ≤ u) :
    x/(V*u) ≤ B*(x/((V*B)*w)) := by
  have hu := hw.trans_le h
  calc x/(V*u) ≤ x/(V*w) := div_le_div_of_nonneg_left hx (by positivity) (by gcongr)
    _ = _ := by field_simp

theorem mark_shift (hν : IsFreeBoundaryState betaChi ν) (hq : 0 ≤ S.q) (a : ↥S.box) (hφ : ∀ x, 0 ≤ φ x) (y : ↥S.box) :
    (medium hν v S hq).mark φ y ≤ ENNReal.ofReal ((2^k)^3) * (medium hν (v+k) (seat S a) hq).mark (shrink k φ) y := by
  change ENNReal.ofReal _ ≤ ENNReal.ofReal _ * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  change φ (place v S.o y.val) / (((2:ℝ)^v)^3 * amplitude ν (2^v)) ≤
    (2^k)^3 * (φ ((2:ℝ)^k • place (v+k) S.o y.val) / (((2:ℝ)^(v+k))^3 * amplitude ν (2^(v+k))))
  rw [place_shift,pow_add,mul_pow]
  exact unit_ratio (hφ _) (by positivity) (by positivity) (amplitude_pos hν _) (units_shift hν k v).2

theorem spot_shift (hν : IsFreeBoundaryState betaChi ν) (hq : 0 ≤ S.q) (a : ↥S.box) (hκ : ∀ x, 0 ≤ κ x) (y : ↥S.box) :
    (medium hν v S hq).spot κ y ≤ ENNReal.ofReal (((2^k)^3)^2) * (medium hν (v+k) (seat S a) hq).spot (shrink k κ) y := by
  change ENNReal.ofReal _ ≤ ENNReal.ofReal _ * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  change κ (place v S.o y.val) / ((((2:ℝ)^v)^3)^2 * axial ν (2^v)) ≤
    ((2^k)^3)^2 * (κ ((2:ℝ)^k • place (v+k) S.o y.val) / ((((2:ℝ)^(v+k))^3)^2 * axial ν (2^(v+k))))
  rw [place_shift,pow_add,mul_pow,mul_pow]
  exact unit_ratio (hκ _) (by positivity) (by positivity) (axial_pos hν _) (units_shift hν k v).1

theorem size_shift (hν : IsFreeBoundaryState betaChi ν) (hq : 0 ≤ S.q) (a : ↥S.box) (T : Set ↥S.box) :
    (medium hν (v+k) (seat S a) hq).size T ≤ (medium hν v S hq).size T := by
  refine Finset.sum_le_sum fun y _ => Set.indicator_le_indicator (ENNReal.ofReal_le_ofReal ?_)
  change 1/((2:ℝ)^(v+k))^3 ≤ 1/((2:ℝ)^v)^3
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_add_right v k)) 3)

theorem drop_shift (hν : IsFreeBoundaryState betaChi ν) (hq : 0 ≤ S.q) (a : ↥S.box) (hf : ∀ x, 0 ≤ f x)
    (hh : ∀ x, 0 ≤ h x) {r : ↥S.box → ℝ} (hr : 0 ≤ r) (hrq : r ≤ S.q) (y : ↥S.box) :
    (medium hν v S hq).drop f h r y ≤
      ((2^k)^3)^2 * (medium hν (v+k) (seat S a) hq).drop (shrink k f) (shrink k h) r y := by
  have hB : (1:ℝ) ≤ (2^k)^3 := one_le_pow₀ (one_le_pow₀ one_le_two)
  have e (f : Space → ℝ) : (shrink k f ∘ fun x : ↥S.box => place (v+k) S.o x.val) = fun x => f (place v S.o x.val) :=
    funext fun x => congrArg f (place_shift k v S.o x.val)
  have g₁ : 0 ≤ near S.graph S.q y (fun x => f (place v S.o x.val)) - near S.graph r y (fun x => f (place v S.o x.val)) :=
    sub_nonneg.mpr (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (response_mono _ hrq ..) (hf _))
  have g₂ : 0 ≤ cross S.graph S.q y (fun x => f (place v S.o x.val)) (fun x => h (place v S.o x.val)) -
      cross S.graph r y (fun x => f (place v S.o x.val)) (fun x => h (place v S.o x.val)) := by
    refine sub_nonneg.mpr (div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_) zero_le_two)
    exact mul_le_mul_of_nonneg_left (pairResponse_mono _ hr hrq ..) (mul_nonneg (hf _) (hh _))
  have hu := units_shift hν k v
  have ha := axial_pos hν (2^(v+k))
  have hb := amplitude_pos hν (2^(v+k))
  change (near S.graph S.q y (fun x => f (place v S.o x.val)) / (((2:ℝ)^v)^3 * axial ν (2^v)) -
      near S.graph r y (fun x => f (place v S.o x.val)) / (((2:ℝ)^v)^3 * axial ν (2^v))) +
    (cross S.graph S.q y (fun x => f (place v S.o x.val)) (fun x => h (place v S.o x.val)) /
        ((((2:ℝ)^v)^3)^2 * axial ν (2^v) * amplitude ν (2^v)) -
      cross S.graph r y (fun x => f (place v S.o x.val)) (fun x => h (place v S.o x.val)) /
        ((((2:ℝ)^v)^3)^2 * axial ν (2^v) * amplitude ν (2^v))) ≤
    ((2^k)^3)^2 * ((near S.graph S.q y (shrink k f ∘ fun x : ↥S.box => place (v+k) S.o x.val) / (((2:ℝ)^(v+k))^3 * axial ν (2^(v+k))) -
      near S.graph r y (shrink k f ∘ fun x : ↥S.box => place (v+k) S.o x.val) / (((2:ℝ)^(v+k))^3 * axial ν (2^(v+k)))) +
    (cross S.graph S.q y (shrink k f ∘ fun x : ↥S.box => place (v+k) S.o x.val) (shrink k h ∘ fun x : ↥S.box => place (v+k) S.o x.val) /
        ((((2:ℝ)^(v+k))^3)^2 * axial ν (2^(v+k)) * amplitude ν (2^(v+k))) -
      cross S.graph r y (shrink k f ∘ fun x : ↥S.box => place (v+k) S.o x.val) (shrink k h ∘ fun x : ↥S.box => place (v+k) S.o x.val) /
        ((((2:ℝ)^(v+k))^3)^2 * axial ν (2^(v+k)) * amplitude ν (2^(v+k)))))
  rw [e f,e h]
  simp only [← sub_div]
  have h₁ := unit_ratio (V := ((2:ℝ)^v)^3) (B := (2^k)^3) g₁ (by positivity) (by positivity) ha hu.1
  have h₂ := unit_ratio (V := (((2:ℝ)^v)^3)^2) (B := ((2^k)^3)^2) g₂ (by positivity) (by positivity) (mul_pos ha hb)
    (mul_le_mul hu.1 hu.2 hb.le (ha.le.trans hu.1))
  rw [← mul_assoc,← mul_assoc,← mul_pow,← mul_pow,← pow_add] at h₂
  rw [← mul_pow,← pow_add] at h₁
  rw [mul_add]
  refine add_le_add (h₁.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hB two_ne_zero) (by positivity))) h₂

/-- The calm of the marked time at the larger scale gives the calm at the smaller scale. -/
theorem calm_shift (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) {v : ℕ → ℕ} {S : ℕ → Arrival} (hq : ∀ i, 0 ≤ (S i).q)
    (a : ∀ i, ↥(S i).box) {𝒰 : Filter ℕ} (hκ : Window κ ρ)
    (hc : Calm 𝒰 (media hν (fun i => v i+k) (fun i => seat (S i) (a i)) hq) (ρ/2^k)
      (fun i => (media hν (fun i => v i+k) (fun i => seat (S i) (a i)) hq i).spot (shrink k κ))
        fun i => (media hν (fun i => v i+k) (fun i => seat (S i) (a i)) hq i).raw (shrink k f)) :
    Calm 𝒰 (media hν v S hq) ρ (fun i => (media hν v S hq i).spot κ) fun i => (media hν v S hq i).raw f := by
  let B : ℝ := (2^k)^3
  have hws {l : List (Space → ℝ)} (hl : Windows l ρ) : Windows (l.map (shrink k)) (ρ/2^k) := fun φ hφ => by
    obtain ⟨ψ,hψ,rfl⟩ := List.mem_map.mp hφ
    exact shrink_window (hl ψ hψ) k
  have hσ (i : ℕ) := spot_shift (k := k) (v := v i) hν (hq i) (a i) hκ.nonneg
  have hm {l : List (Space → ℝ)} (hl : Windows l ρ) (i : ℕ) (φ) (hφ : φ ∈ l) :=
    mark_shift (k := k) (v := v i) hν (hq i) (a i) (hl φ hφ).nonneg
  constructor
  · intro l φ hl hφ ε hε
    let C : ℝ≥0∞ := ENNReal.ofReal (B^2) * ENNReal.ofReal B^l.length * ENNReal.ofReal B
    have hC : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) ENNReal.ofReal_ne_top
    obtain ⟨δ,hδ,hd⟩ := hc.fixed (l.map (shrink k)) (shrink k φ) (hws hl) (shrink_window hφ k) (ε/(C+1))
      (ENNReal.div_ne_zero.mpr ⟨hε,by simp [hC]⟩)
    refine ⟨δ,hδ,hd.mono fun i hi T hT hs => ?_⟩
    let N := media hν v S hq i
    let N' := media hν (fun i => v i+k) (fun i => seat (S i) (a i)) hq i
    have h₁ := hi T (fun y hy => by
      have := hT y hy
      change ‖place (v i+k) (S i).o y.val‖ ≤ ρ/2^k
      change ‖place (v i) (S i).o y.val‖ ≤ ρ at this
      rw [← place_shift k,norm_smul,Real.norm_of_nonneg (by positivity)] at this
      rwa [le_div_iff₀' (by positivity)]) ((size_shift hν (hq i) (a i) T).trans hs)
    let m : (Space → ℝ) → ↥(S i).box → ℝ≥0∞ := N.mark
    let m' : (Space → ℝ) → ↥(S i).box → ℝ≥0∞ := fun φ => N'.mark (shrink k φ)
    have e : (l.map (shrink k)).map N'.mark = l.map m' := List.map_map ..
    have h₂ : load N.graph (N.spot κ) (l.map m ++ [T.indicator (m φ)]) (N.raw f) N.q ≤
        C * load N.graph (N'.spot (shrink k κ)) (l.map m' ++ [T.indicator (m' φ)])
          (N'.raw (shrink k f)) N.q := by
      rw [load_append _ N.nonneg,load_append _ N.nonneg,raw_shift (k := k) hν (hq i) (a i) f]
      have hΦ := measurable_beats N.graph (T.indicator (m' φ)) (N'.raw (shrink k f))
      refine (mass_mono N.graph N.nonneg (Ψ := fun u r => ENNReal.ofReal B * ∑ y, T.indicator (m' φ) y *
        beat N.graph (N'.raw (shrink k f)) u y r) fun u r _ _ => ?_).trans ?_
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ _
        by_cases hy : y ∈ T
        · rw [Set.indicator_of_mem hy,Set.indicator_of_mem hy]
          exact mark_shift hν (hq i) (a i) hφ.nonneg y
        · rw [Set.indicator_of_notMem hy]
          exact zero_le
      · rw [mass_scale N.graph hΦ]
        refine (mul_le_mul_right (mass_rate N.graph N.nonneg hΦ (hσ i) l (hm hl i)) _).trans (le_of_eq ?_)
        simp only [C]
        ring
    change load N.graph (N'.spot (shrink k κ)) ((l.map (shrink k)).map N'.mark ++ [T.indicator (m' φ)])
      (N'.raw (shrink k f)) N.q ≤ _ at h₁
    rw [e] at h₁
    refine h₂.trans ((mul_le_mul_right h₁ _).trans ?_)
    rw [mul_comm]
    exact (mul_le_mul_right le_self_add _).trans (ENNReal.div_mul_cancel (by simp) (by simp [hC])).le
  · intro l w φ f' h' hl hw hφ hf' hh'
    let C : ℝ≥0∞ := ENNReal.ofReal (B^2) * ENNReal.ofReal B^(l ++ [w]).length * ENNReal.ofReal (B^2*B)
    have hC : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) ENNReal.ofReal_ne_top
    have h₀ := ENNReal.Tendsto.const_mul (a := C) (hc.faded (l.map (shrink k)) (shrink k w) (shrink k φ) (shrink k f')
      (shrink k h') (hws hl) (shrink_window hw k) (shrink_window hφ k) (shrink_window hf' k) (shrink_window hh' k)) (.inr hC)
    rw [mul_zero] at h₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀ (fun _ => zero_le) fun i => ?_
    let N := media hν v S hq i
    let N' := media hν (fun i => v i+k) (fun i => seat (S i) (a i)) hq i
    have hL : Windows (l ++ [w]) ρ := hl.append (Windows.single hw)
    have hΦ := N'.measurable_fade (shrink k φ) (shrink k f') (shrink k h') (N'.raw (shrink k f))
    let m : (Space → ℝ) → ↥(S i).box → ℝ≥0∞ := N.mark
    let m' : (Space → ℝ) → ↥(S i).box → ℝ≥0∞ := fun φ => N'.mark (shrink k φ)
    have e : (l.map (shrink k) ++ [shrink k w]).map N'.mark = (l ++ [w]).map m' := by
      rw [show l.map (shrink k) ++ [shrink k w] = (l ++ [w]).map (shrink k) by simp]
      exact List.map_map ..
    change Order.mass N.graph (N.spot κ) ((l ++ [w]).map m) (N.fade φ f' h' (N.raw f)) N.q ≤
      C * Order.mass N.graph (N'.spot (shrink k κ)) ((l.map (shrink k) ++ [shrink k w]).map N'.mark)
        (N'.fade (shrink k φ) (shrink k f') (shrink k h') (N'.raw (shrink k f))) N.q
    rw [e,raw_shift (k := k) hν (hq i) (a i) f]
    refine (mass_mono N.graph N.nonneg (Ψ := fun u r => ENNReal.ofReal (B^2*B) *
      N'.fade (shrink k φ) (shrink k f') (shrink k h') (N'.raw (shrink k f)) u r) fun u r hr hrq => ?_).trans ?_
    · rw [Medium.fade,Medium.fade,Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have h₁ : ENNReal.ofReal (N.drop f' h' r y) ≤ ENNReal.ofReal (B^2) * ENNReal.ofReal (N'.drop (shrink k f') (shrink k h') r y) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (drop_shift hν (hq i) (a i) hf'.nonneg hh'.nonneg hr hrq y)
      have h₂ := mark_shift (k := k) (v := v i) hν (hq i) (a i) hφ.nonneg y
      refine (mul_le_mul' h₁ (mul_le_mul_left h₂ _)).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity)]
      change _ * _ * (ENNReal.ofReal B * _ * beat N.graph _ u y r) = _ * _ * (_ * (_ * beat N.graph _ u y r))
      ring
    · rw [mass_scale N.graph hΦ]
      refine (mul_le_mul_right (mass_rate N.graph N.nonneg hΦ (hσ i) (l ++ [w]) (hm hL i)) _).trans (le_of_eq ?_)
      simp only [C]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end

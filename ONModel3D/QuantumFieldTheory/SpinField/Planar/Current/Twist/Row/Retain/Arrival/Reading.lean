module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Medium

/-! Ordered mixtures for an arbitrary finite graph. The endpoint
weight is normalized by the actual mass of the chart panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open Long.Cone
open Long.Cone.State (Window place potential green)
open Height.Wave (Space)
open scoped ENNReal Topology
open Long.Cone.Flow (ordered)
open Long.Cone.Full (joined)
open Long.Cone.Order (Regular Local Start Windows clean pot wave exists_base ordered_congr
  clean_potential tail_wave tail_congr list_limit cut_window cut_le load_scale site_limit cut cut_nonneg load final_one)
open Threshold QFTInfra.Foundation

/-- The product of several clocks, each with a fixed window. -/
def clocks (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
    (l : List (Space → ℝ)) (r : S.I → ℝ) : ℝ :=
  (l.map fun φ => (∑ y, φ (place v S.o (S.loc y)) * (S.q y - r y)) /
    (((2:ℝ)^v)^3 * Qualification.amplitude ν (2^v))).prod

/-- The joint reading of the marks and the terminal window, divided by the row mass. -/
def reading (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
    (l : List (Space → ℝ)) (f : Space → ℝ) : ℝ :=
  (∑ b, f (place v S.o (S.loc b)) * ∫ t, clocks S ν v l (t 0) ∂Marked.law S.graph S.q S.a b) /
    S.row v

/-- The terminal vertex has the limiting law h. -/
def Ended (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ) (𝒰 : Filter ℕ)
    (S : ℕ → Arrival) (h : Measure Space) : Prop :=
  h Set.univ ≤ 1 ∧ ∀ f : Space → ℝ, Window f 8 →
    Tendsto (fun i => reading (S i) ν (v i) [] f) 𝒰 (𝓝 (∫ x, f x ∂h))

/-- All products of clocks follow the potential after a first mark with measure k. -/
def Carried (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ) (𝒰 : Filter ℕ)
    (S : ℕ → Arrival) (U : Space → ℝ) (k : Measure Space) : Prop :=
  IsFiniteMeasure k ∧ ∀ (l : List (Space → ℝ)) (f : Space → ℝ), l ≠ [] →
    (∀ φ ∈ l, Window φ 8) → Window f 8 →
      Tendsto (fun i => reading (S i) ν (v i) l f) 𝒰
        (𝓝 (l.permutations.map fun m => ordered U k m f).sum)

/-- A joint reading of clocks between two leg windows, in the radii of the arrival state. -/
def between (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
    (L : List (Space → ℝ)) (a b : Space → ℝ) : ℝ :=
  ∑ x, ∑ y, a (place v S.o (S.loc x)) * b (place v S.o (S.loc y)) *
    ∫ t, clocks S ν v L (t 0) ∂Marked.law S.graph S.q x y

/-- The formula for one and for two marks near the centre of the arrival states. -/
def Inner (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ) (𝒰 : Filter ℕ)
    (S : ℕ → Arrival) (U : Space → ℝ) (α : ℝ) : Prop :=
  ∀ (L : List (Space → ℝ)) (a b : Space → ℝ), L ≠ [] → L.length ≤ 2 →
    (∀ φ ∈ L, Window φ 8) → Window a 8 → Window b 8 →
      Tendsto (fun i => between (S i) ν (v i) L a b / (((2:ℝ)^(v i))^6 * axial ν (2^(v i)))) 𝒰
        (𝓝 (joined U α L a b))


variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

section
variable {v : ℕ} {S : Arrival} {l : List (Space → ℝ)} {f a b : Space → ℝ}

theorem reading_joint (hν : IsFreeBoundaryState betaChi ν) (hq : 0 ≤ S.q) :
    reading S ν v l f = (medium hν v S hq).joint (active v S) l
      fun x => f (place v S.o (S.loc x)) := by
  change _ = ∑ x : S.I, active v S x * ∑ y : S.I, f (place v S.o (S.loc y)) *
    ∫ t, clocks S ν v l (t 0) ∂Marked.law S.graph S.q x y
  rw [Finset.sum_eq_single_of_mem S.a (Finset.mem_univ _) fun x _ hx => by
    rw [active,ite_eq_right hx,zero_mul],active,ite_eq_left rfl,reading,div_eq_inv_mul]

theorem between_joint (hν : IsFreeBoundaryState betaChi ν) (hq : 0 ≤ S.q) :
    between S ν v l a b / (((2:ℝ)^v)^6 * axial ν (2^v)) = (medium hν v S hq).joint
      (fun x => a (place v S.o (S.loc x)) / ((((2:ℝ)^v)^3)^2 * axial ν (2^v))) l
        fun x => b (place v S.o (S.loc x)) := by
  rw [Long.Cone.Order.Medium.joint,between,Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← pow_mul]
  change _ = _ / _ * (b (place v S.o (S.loc y)) *
    ∫ t, clocks S ν v l (t 0) ∂Marked.law S.graph S.q x y)
  ring


end

variable {v : ℕ → ℕ} {S : ℕ → Arrival} {𝒰 : Ultrafilter ℕ}
  {g : Point 2 → ℝ} {C₀ α ρ : ℝ} {M : ℕ}

private theorem real_limit {a : ℕ → ℝ} {L : ℝ} (ha : ∀ i, 0 ≤ a i) (hL : 0 ≤ L)
    (h : Tendsto (fun i => ENNReal.ofReal (a i)) 𝒰 (𝓝 (ENNReal.ofReal L))) :
    Tendsto a 𝒰 (𝓝 L) := by
  have ht := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
  rw [ENNReal.toReal_ofReal hL] at ht
  exact ht.congr fun i => ENNReal.toReal_ofReal (ha i)

/-- All joint readings from the active vertex follow the potential after the first mark. -/
theorem carried (hν : IsFreeBoundaryState betaChi ν) (hq : ∀ i, 0 ≤ (S i).q)
    (hr : ∀ i, 0 < (S i).row (v i)) (hG : Regular (clean g)) (hα : 0 < α) (hρ : 8 < ρ)
    (H : Local 𝒰 (media hν v S hq) (clean g) C₀ α 8 ρ)
    (hσ : Start 𝒰 (media hν v S hq) ρ (source hν v S hq)) :
    ∃ k : Measure Space, Carried ν v 𝒰 S (potential α g) k := by
  obtain ⟨κ,hκ⟩ := exists_base (ρ := (8+ρ)/2) (by linarith only [hρ])
  obtain ⟨k,hk,hc⟩ := hσ.carried H hG hα hκ (by linarith only [hρ]) (by linarith only [hρ])
  refine ⟨k,hk,fun l f hne hl hf => ?_⟩
  have hn {m : List (Space → ℝ)} (hm : Windows m 8) (hm' : m ≠ []) :
      0 ≤ Flow.ordered (potential α g) k m f := by
    obtain ⟨φ,t,rfl⟩ := List.exists_cons_of_ne_nil hm'
    rw [← ordered_congr (clean_potential g α)]
    refine integral_nonneg fun x => mul_nonneg ((hm φ List.mem_cons_self).nonneg x) ?_
    rw [tail_wave]
    exact mul_nonneg (by positivity) (hG.pot_nonneg (hG.wave_window
      (fun ψ hψ => hm ψ (List.mem_cons_of_mem _ hψ)) hf).nonneg x)
  have hperm (m) (hm : m ∈ l.permutations) : Windows m 8 ∧ m ≠ [] := by
    have hp := List.mem_permutations.mp hm
    refine ⟨Windows.perm hl hp,fun h => hne ?_⟩
    rw [h] at hp
    exact (List.nil_perm.mp hp)
  obtain ⟨h₀,h₁⟩ := list_limit (𝒰 := 𝒰) l.permutations
    (F := fun m i => (media hν v S hq i).read (source hν v S hq i) m f)
    (L := fun m => Flow.ordered (potential α g) k m f)
    (fun m hm => hn (hperm m hm).1 (hperm m hm).2) fun m hm => by
      obtain ⟨φ,t,rfl⟩ := List.exists_cons_of_ne_nil (hperm m hm).2
      have hw := (hperm _ hm).1
      rw [← ordered_congr (clean_potential g α)]
      exact hc φ t f (hw φ List.mem_cons_self) (fun ψ hψ => hw ψ (List.mem_cons_of_mem _ hψ)) hf
  have hln : ∀ φ ∈ l, ∀ x, 0 ≤ φ x := fun φ hφ => (hl φ hφ).nonneg
  have he (i : ℕ) : ENNReal.ofReal (reading (S i) ν (v i) l f) = (l.permutations.map fun m =>
      (media hν v S hq i).read (source hν v S hq i) m f).sum := by
    rw [reading_joint hν (hq i)]
    exact (media hν v S hq i).joint_orders (active_nonneg (hr i)) (fun _ => hf.nonneg _) hln
  refine real_limit (fun i => ?_) h₀ (by simpa only [he] using h₁)
  rw [reading_joint hν (hq i)]
  exact (media hν v S hq i).joint_nonneg (active_nonneg (hr i)) (fun _ => hf.nonneg _) hln

/-- All joint readings between two local windows in the radii of the arrival states. -/
theorem between_limit (hν : IsFreeBoundaryState betaChi ν) (hq : ∀ i, 0 ≤ (S i).q)
    (hG : Regular (clean g)) (hα : 0 < α) (hρ : 8 < ρ)
    (H : Local 𝒰 (media hν v S hq) (clean g) C₀ α 8 ρ) (L : List (Space → ℝ)) (a b : Space → ℝ)
    (hL : Windows L 8) (ha : Window a 8) (hb : Window b 8) :
    Tendsto (fun i => between (S i) ν (v i) L a b / (((2:ℝ)^(v i))^6 * axial ν (2^(v i)))) 𝒰
      (𝓝 (Full.joined (potential α g) α L a b)) := by
  obtain ⟨κ,hκ⟩ := exists_base (ρ := ρ) (by linarith only [hρ])
  have hI (m) (hm : Windows m 8) : 0 ≤ ∫ x, a x * pot (clean g) (wave (clean g) m b) x :=
    integral_nonneg fun x => mul_nonneg (ha.nonneg x) (hG.pot_nonneg (hG.wave_window hm hb).nonneg x)
  have hval (m : List (Space → ℝ)) : α⁻¹ * ∫ x, a x * Flow.tail (potential α g) m b x =
      α^m.length * ∫ x, a x * pot (clean g) (wave (clean g) m b) x := by
    rw [← tail_congr (clean_potential g α)]
    simp only [tail_wave]
    rw [← integral_const_mul,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    field_simp
    ring
  obtain ⟨h₀,h₁⟩ := list_limit (𝒰 := 𝒰) L.permutations
    (F := fun m i => (media hν v S hq i).read ((media hν v S hq i).spot a) m b)
    (L := fun m => α⁻¹ * ∫ x, a x * Flow.tail (potential α g) m b x)
    (fun m hm => by
      rw [hval]
      exact mul_nonneg (by positivity) (hI m (Windows.perm hL (List.mem_permutations.mp hm))))
    fun m hm => by
      rw [hval]
      exact H.limit hG hα.le hκ (Window.mono ha hρ.le)
        (Windows.perm hL (List.mem_permutations.mp hm)) hb hρ
  have hs (i : ℕ) (x : (S i).I) : 0 ≤ a (place (v i) (S i).o ((S i).loc x)) /
      ((((2:ℝ)^(v i))^3)^2 * axial ν (2^(v i))) :=
    div_nonneg (ha.nonneg _) (mul_nonneg (by positivity) (medium hν (v i) (S i) (hq i)).unit_pos.le)
  have hLn : ∀ φ ∈ L, ∀ x, 0 ≤ φ x := fun φ hφ => (hL φ hφ).nonneg
  have he (i : ℕ) : ENNReal.ofReal (between (S i) ν (v i) L a b /
      (((2:ℝ)^(v i))^6 * axial ν (2^(v i)))) = (L.permutations.map fun m =>
        (media hν v S hq i).read ((media hν v S hq i).spot a) m b).sum := by
    rw [between_joint hν (hq i)]
    exact (media hν v S hq i).joint_orders (hs i) (fun _ => hb.nonneg _) hLn
  have hj : Full.joined (potential α g) α L a b =
      (L.permutations.map fun m => α⁻¹ * ∫ x, a x * Flow.tail (potential α g) m b x).sum := by
    rw [Full.joined,List.sum_map_mul_left]
  rw [hj]
  refine real_limit (fun i => ?_) h₀ (by simpa only [he] using h₁)
  rw [between_joint hν (hq i)]
  exact (media hν v S hq i).joint_nonneg (hs i) (fun _ => hb.nonneg _) hLn

/-- The two mark formula near the centre of the arrival states. -/
theorem inner_formula (hν : IsFreeBoundaryState betaChi ν) (hq : ∀ i, 0 ≤ (S i).q)
    (hG : Regular (clean g)) (hα : 0 < α) (hρ : 8 < ρ)
    (H : Local 𝒰 (media hν v S hq) (clean g) C₀ α 8 ρ) :
    Inner ν v 𝒰 S (potential α g) α :=
  fun L a b _ _ hL ha hb => between_limit hν hq hG hα hρ H L a b hL ha hb

/-- The terminal vertex has a limiting law of mass at most one. -/
theorem ended (hν : IsFreeBoundaryState betaChi ν) (hS : ∀ i, (S i).Ready M (v i)) :
    ∃ h : Measure Space, Ended ν v 𝒰 S h := by
  have hq (i : ℕ) : 0 ≤ (S i).q := (hS i).nonneg
  have hcut := cut_window (show (8:ℝ) < 9 by norm_num)
  have hone (i : ℕ) : (media hν v S hq i).read (source hν v S hq i) [] (cut 8 9) ≤ 1 := by
    have h₁ : (media hν v S hq i).read (source hν v S hq i) [] (cut 8 9) ≤
        ENNReal.ofReal 1 * load (S i).graph (fun x => ENNReal.ofReal (active (v i) (S i) x)) []
          (onPanel (S i) (v i)) (S i).q :=
      load_scale (S i).graph (hq i) (raw_panel (by norm_num) hcut (cut_le 8 9))
    refine h₁.trans ?_
    rw [ENNReal.ofReal_one,one_mul,← final_one (S i).graph (hq i),source_law measurable_const]
    have ht (b : (S i).I) : Marked.total (S i).graph (S i).q (S i).a b (fun _ => 1) =
        ENNReal.ofReal (response (S i).graph (S i).q (S i).a b) := Marked.total_one _ (hq i) _ _
    have hr := (hS i).row_pos
    simp only [ht]
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => response_nonneg ..,
      ← ENNReal.ofReal_mul (inv_pos.mpr hr).le]
    change ENNReal.ofReal (((S i).row (v i))⁻¹ * (S i).row (v i)) ≤ 1
    rw [inv_mul_cancel₀ hr.ne',ENNReal.ofReal_one]
  obtain ⟨k,hk,hk₁,_,hk₂⟩ := site_limit (𝒰 := 𝒰) (M := media hν v S hq)
    (fun i => (media hν v S hq i).pull (source hν v S hq i)) ENNReal.one_ne_top
    (show (8:ℝ) < 9 by norm_num) (.of_forall fun i => by
      rw [← (media hν v S hq i).read_pull _ (cut_nonneg 8 9)]
      exact hone i)
  refine ⟨k,hk₁,fun f hf => ?_⟩
  have ht := hk₂ f hf
  simp only [← fun i => (media hν v S hq i).read_pull (source hν v S hq i) hf.nonneg] at ht
  obtain ⟨B,_,hB⟩ := Long.Cone.Order.Window.bounded hf
  have hi : Integrable f k := (integrable_const B).mono' hf.continuous.measurable.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_of_nonneg (hf.nonneg x)]; exact hB x)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hf.nonneg)] at ht
  have he (i : ℕ) : ENNReal.ofReal (reading (S i) ν (v i) [] f) =
      (media hν v S hq i).read (source hν v S hq i) [] f := by
    rw [reading_joint hν (hq i)]
    refine ((media hν v S hq i).joint_orders (active_nonneg (hS i).row_pos) (fun _ => hf.nonneg _)
      fun φ hφ => absurd hφ List.not_mem_nil).trans ?_
    simp only [List.permutations_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rfl
  have h₀ (i : ℕ) : 0 ≤ reading (S i) ν (v i) [] f := by
    rw [reading_joint hν (hq i)]
    exact (media hν v S hq i).joint_nonneg (active_nonneg (hS i).row_pos) (fun _ => hf.nonneg _)
      fun φ hφ => absurd hφ List.not_mem_nil
  have hr := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp ht
  rw [ENNReal.toReal_ofReal (integral_nonneg hf.nonneg)] at hr
  refine hr.congr fun i => ?_
  rw [Function.comp_apply,← he,ENNReal.toReal_ofReal (h₀ i)]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival
end

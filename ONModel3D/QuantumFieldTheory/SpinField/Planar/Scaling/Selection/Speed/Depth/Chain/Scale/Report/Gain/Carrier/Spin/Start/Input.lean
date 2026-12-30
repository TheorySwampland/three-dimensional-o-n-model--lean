module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Class
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The start of a symmetric letter function lies in the two classes of
the spin chain. Its hidden function is a sum of copies of one mean, and
all sizes are bounded by the number of cells in the block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory ProbabilityTheory Reference
open Critical Stress.Fixed Meet
open NonGaussian (betaChi)
open Recovery.Layer.Band.Tree (one combine child extent power)
open Recovery.Letter (Word Tag.Color)
open Recovery.Letter.Restart (Repeated)
open Recovery.Letter.Restart.Symmetry (Group3 site site_box digit)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    {m M ℓ r ρ : ℕ} {β : Group3 →* Equiv.Perm B} {P : Recovery.Letter.Sensor B 0 ℓ}
    {F : (Site → B) → ℝ} {ν : ProbabilityMeasure Ω} {c : ℝ}

/-- The mean of a letter function for fixed spins. -/
def cellValue (P : Recovery.Letter.Sensor B 0 ℓ) (F : (Site → B) → ℝ) (σ : Ω) : ℝ :=
  ∫ w, F w ∂(reader P).given σ

theorem cell_shift (hP : Repeated ℓ P.read) (hF : DependsOn F (box r : Set Site)) (d : Site) (σ : Ω) :
    ∫ w, F (Reference.shift d w) ∂(reader P).given σ = cellValue P F (θ (width ℓ • d) σ) := by
  obtain ⟨g,hg⟩ := read_word hF
  have hc : Function.Injective fun i : ↥(box r) => d+i.val := fun x y h => Subtype.ext (add_left_cancel h)
  have h₁ := pick_mean (reader P) σ hc g (u := Pi.instFintype)
  have h₂ := pick_mean (reader P) (θ (width ℓ • d) σ) (c := fun i : ↥(box r) => i.val)
    Subtype.val_injective g (u := Pi.instFintype)
  have h₃ : ∫ w, F (Reference.shift d w) ∂(reader P).given σ =
      ∫ w, g (w ∘ fun i : ↥(box r) => d+i.val) ∂(reader P).given σ :=
    integral_congr_ae (.of_forall fun w => hg _)
  have h₄ : cellValue P F (θ (width ℓ • d) σ) =
      ∫ w, g (w ∘ fun i : ↥(box r) => i.val) ∂(reader P).given (θ (width ℓ • d) σ) :=
    integral_congr_ae (.of_forall fun w => hg _)
  rw [h₃,h₄,h₁,h₂]
  refine sum_congr rfl fun y _ => congrArg (·*g y) (prod_congr rfl fun i _ => ?_)
  change (P.read σ (d+i.val)).mass (y i) = (P.read (θ (width ℓ • d) σ) i.val).mass (y i)
  rw [hP σ (d+i.val),hP (θ (width ℓ • d) σ) i.val,shift_shift]
  simp only [Stress.Fixed.Construction.Mesh.Root.Block.center,zero_add,smul_add]

theorem start_gather (hP : Repeated ℓ P.read) (hF : DependsOn F (box r : Set Site)) (M : ℕ) :
    startValue (reader P) M F = gather (width ℓ) M (cellValue P F) :=
  funext fun σ => sum_congr rfl fun d _ => cell_shift hP hF d σ

theorem cell_bound (hF : DependsOn F (box r : Set Site)) (hc : ∀ w, |F w| ≤ c) (σ : Ω) :
    |cellValue P F σ| ≤ c := by
  refine abs_integral_le_integral_abs.trans ((integral_mono (word_integrable hF _).abs
    (integrable_const c) hc).trans_eq ?_)
  rw [integral_const,probReal_univ,one_smul]

theorem cell_mean {κ δ : ℝ} {p : Letters B} (h : Reported ν p P κ δ)
    (hF : DependsOn F (box r : Set Site)) :
    ∫ σ, cellValue P F σ ∂ν.toMeasure = ∫ w, F w ∂p.toMeasure := by
  have hv := visible h.draw
  rw [← hv.map_eq,integral_map hv.measurable.aemeasurable (word_measurable hF).aestronglyMeasurable,
    joint]
  obtain ⟨b,hb⟩ := word_bounded hF
  refine (Measure.integral_compProd (μ := ν.toMeasure) (κ := letter (reader P)) (f := fun q : Ω × (Site → B) => F q.2) ?_).symm
  exact (integrable_const b).mono' ((word_measurable hF).comp measurable_snd).aestronglyMeasurable
    (.of_forall fun q => hb q.2)

theorem cell_even {κ δ : ℝ} {p : Letters B} (h : Reported ν p P κ δ) (hU : Covariant β (reader P))
    (hc : ∀ i a, Continuous fun σ => (P.read σ i).mass a) (hF : DependsOn F (box r : Set Site))
    (hinv : ∀ a w, F (carry β a w) = F w) (hzero : ∫ w, F w ∂p.toMeasure = 0) :
    cellValue P F ∈ Even ν :=
  ⟨⟨fun a σ => (given_carry hU a σ hF).trans (integral_congr_ae (.of_forall fun w => hinv a w)),
    (cell_mean h hF).trans hzero⟩,poly_continuous hc hF⟩

/-- The function on one cell of the grid which gives the hidden function. -/
def inputValue (P : Recovery.Letter.Sensor B 0 ℓ) (m M : ℕ) (F : (Site → B) → ℝ) (σ : Ω) : ℝ :=
  (box m).card*gather (width ℓ) M (cellValue P F) σ

theorem start_spread (hP : Repeated ℓ P.read) (hF : DependsOn F (box r : Set Site)) (m M : ℕ) :
    startValue (reader P) (combine m M) F =
      spread (grid (width M*width ℓ) m) (inputValue P m M F) := by
  have hc : ((box m).card:ℝ) ≠ 0 := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
    have := width_pos m
    positivity
  rw [start_gather hP hF,← gather_gather]
  funext σ
  rw [spread_grid (Nat.mul_pos (width_pos M) (width_pos ℓ))]
  unfold inputValue gather
  rw [← mul_sum,inv_mul_cancel_left₀ hc]

theorem input_bound (hF : DependsOn F (box r : Set Site)) (hc : ∀ w, |F w| ≤ c) (m M : ℕ) (σ : Ω) :
    |inputValue P m M F σ| ≤ (box m).card*((box M).card*c) := by
  unfold inputValue
  rw [abs_mul,Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ c fun d _ => cell_bound hF hc _).trans_eq
    (nsmul_eq_mul _ _))

theorem input_support (hF : DependsOn F (box r : Set Site)) (hr : r ≤ M) (m : ℕ) :
    DependsOn (inputValue P m M F) (box (width M*width ℓ) : Set Site) := by
  have h₁ : DependsOn (cellValue P F) (box (combine r ℓ) : Set Site) :=
    poly_support P (fun i hi => tile_box hi) hF
  have h₂ : width ℓ*M+combine r ℓ ≤ width M*width ℓ := by
    have h₃ : r*width ℓ ≤ M*width ℓ := Nat.mul_le_mul_right _ hr
    have h₄ : ℓ ≤ width ℓ := by unfold width; omega
    have h₅ : width M*width ℓ = M*width ℓ+M*width ℓ+width ℓ := by
      change (2*M+1)*width ℓ = _
      ring
    unfold combine
    rw [h₅,Nat.mul_comm (width ℓ) M]
    omega
  exact fun σ τ e => congrArg (((box m).card:ℝ)*·) (gather_support h₁ h₂ e)

omit [MeasurableSingletonClass B] [Nonempty B] in
theorem input_even (hν : IsFreeBoundaryState betaChi ν) (h : cellValue P F ∈ Even ν) (m M : ℕ) :
    inputValue P m M F ∈ Even ν := by
  have h₁ := Even.gather hν h (width ℓ) M
  refine ⟨⟨fun a σ => congrArg (((box m).card:ℝ)*·) (h₁.1.1 a σ),?_⟩,continuous_const.mul h₁.2⟩
  unfold inputValue
  rw [integral_const_mul,h₁.1.2,mul_zero]

omit [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B] [Fintype B] in
theorem shift_carry (a : Group3) (d : Site) (w : Site → B) :
    Reference.shift d (carry β a w) = carry β a (Reference.shift (site a.1⁻¹ d) w) := by
  funext i
  change β a (w (site a.1⁻¹ (d+i))) = β a (w (site a.1⁻¹ d+site a.1⁻¹ i))
  rw [Recovery.Letter.Restart.Symmetry.site_add]

/-- The private change moves with the spins. -/
theorem change_covariant (hU : Covariant β (reader P)) {T : Site → Word B M → Law B}
    (hT : Central M ρ T) (hN : Natural β T) (hF : DependsOn F (box r : Set Site))
    (hinv : ∀ a w, F (carry β a w) = F w) (a : Group3) (σ : Ω) (b : B) :
    startChange (reader P) T F (turn a σ) (β a b) = startChange (reader P) T F σ b := by
  have hrule (w : Site → B) : (T 0 (block M 0 (carry β a w))).mass (β a b) = (T 0 (block M 0 w)).mass b := by
    have h₁ := hN a 0 (block M 0 w) b
    rw [← block_carry] at h₁
    have h₂ : site a.1 0 = 0 := by
      have := site_smul' a.1 0 0
      rwa [zero_smul,zero_smul] at this
    rwa [h₂] at h₁
  have hone (d : Site) : covariance (reader P) (turn a σ) T F d (β a b) =
      covariance (reader P) σ T F (site a.1⁻¹ d) b := by
    unfold covariance
    rw [given_carry hU a σ (covariance_poly hT hF d (β a b)),given_carry hU a σ (patch_depends hF d),
      given_carry hU a σ (zone_depends hT 0 (β a b))]
    simp only [shift_carry,hinv,hrule]
  unfold startChange
  simp only [hone]
  exact sum_bij (fun d _ => site a.1⁻¹ d) (fun d hd => (site_box _ _ _).mp hd)
    (fun d _ e _ he => (site a.1⁻¹).injective he) (fun d hd => ⟨site a.1 d,(site_box _ _ _).mp hd,
      site_inverse' _ _⟩) fun d _ => rfl

theorem change_total {T : Site → Word B M → Law B} (hT : Central M ρ T)
    (hF : DependsOn F (box r : Set Site)) (hc : ∀ w, |F w| ≤ c) (σ : Ω) :
    total (startChange (reader P) T F) σ ≤ (box M).card*(2*c) := by
  have hone (d : Site) : ∑ b, |covariance (reader P) σ T F d b| ≤ 2*c := by
    let μ := (reader P).given σ
    let E := ∫ w, F (Reference.shift d w) ∂μ
    have hd := patch_depends hF d
    have hz (b : B) := zone_depends hT 0 b
    have hE : |E| ≤ c := by
      refine abs_integral_le_integral_abs.trans ((integral_mono (word_integrable hd _).abs
        (integrable_const c) fun w => hc _).trans_eq ?_)
      rw [integral_const,probReal_univ,one_smul]
    have h₁ (b : B) : covariance (reader P) σ T F d b =
        ∫ w, (F (Reference.shift d w)-E)*(T 0 (block M 0 w)).mass b ∂μ := by
      simp only [sub_mul]
      rw [integral_sub (word_integrable (covariance_poly hT hF d b) _)
        ((word_integrable (hz b) _).const_mul _),integral_const_mul]
      rfl
    have h₂ (b : B) : |covariance (reader P) σ T F d b| ≤
        ∫ w, 2*c*(T 0 (block M 0 w)).mass b ∂μ := by
      rw [h₁]
      refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (.of_forall fun w => abs_nonneg _) ((word_integrable (hz b) _).const_mul _)
          (.of_forall fun w => ?_))
      change |(F (Reference.shift d w)-E)*(T 0 (block M 0 w)).mass b| ≤ _
      rw [abs_mul,abs_of_pos ((T 0 (block M 0 w)).positive b)]
      refine mul_le_mul_of_nonneg_right ?_ ((T 0 (block M 0 w)).positive b).le
      exact (abs_sub _ _).trans ((add_le_add (hc _) hE).trans_eq (two_mul c).symm)
    refine (sum_le_sum fun b _ => h₂ b).trans_eq ?_
    rw [← integral_finsetSum _ fun b _ => (word_integrable (hz b) _).const_mul _]
    simp only [← mul_sum,Law.total,mul_one]
    rw [integral_const,probReal_univ,one_smul]
  calc
    _ ≤ ∑ b, ∑ d ∈ box M, |covariance (reader P) σ T F d b| :=
      sum_le_sum fun b _ => abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ box M, ∑ b, |covariance (reader P) σ T F d b| := sum_comm
    _ ≤ _ := (sum_le_card_nsmul _ _ _ fun d _ => hone d).trans_eq (nsmul_eq_mul _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Hidden
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Enter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One predetermined entry time per radius. Reading the same hidden
coefficient on two inputs costs their first moment in true volume. -/

@[expose] public section
noncomputable section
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
    {E : Type*} [NormedAddCommGroup E] {ν : ProbabilityMeasure Ω}
    {m s n : ℕ} {K : Channel (width m) B} {c : Law B}
    {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)}
    {q : ℕ → Letters B} {κ δ C η : ℝ} {U : ℕ → E → Ω → ℝ} {π : ℕ → (Ω → ℝ) → E}
    {𝒱 : ℕ → Set (Ω → B → ℝ)} (h : Stage ν m s n K c β ℓ P q κ δ C η U π 𝒱)

variable {a j r : ℕ} {F G : (Site → B) → ℝ}

/-- The hidden trajectory is zero before the layer enters the spin recursion. -/
def start (m : ℕ) (P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)) (U : ℕ → E → Ω → ℝ)
    (π : ℕ → (Ω → ℝ) → E) (a j : ℕ) (F : (Site → B) → ℝ) (i : ℕ) : E :=
  if a+j+1 ≤ i then π (i-1) (hiddenAt m (fun l => width (ℓ l)) U π (a+j)
    (inputValue (P a) m (core m j) F) (i-1-(a+j))) else 0

omit [MeasurableSingletonClass B] [Nonempty B] in
theorem start_zero {i : ℕ} (hi : i < a+j+1) :
    start m P U π a j F i = 0 := ite_eq_right (not_le.mpr hi)

omit [MeasurableSingletonClass B] [Nonempty B] in
theorem start_active (l : ℕ) : start m P U π a j F (a+j+l+1) =
    π (a+j+l) (hiddenAt m (fun k => width (ℓ k)) U π (a+j)
      (inputValue (P a) m (core m j) F) l) := by
  unfold start
  rw [ite_eq_left (by omega),Nat.add_sub_cancel,Nat.add_sub_cancel_left]

include h in
theorem input_local (hF : DependsOn F (box r : Set Site)) (hr : r ≤ core m j) (a : ℕ) :
    IsBoundedObservable (inputValue (P a) m (core m j) F) ∧
    DependsOn (inputValue (P a) m (core m j) F) (box (width (ℓ (a+j))) : Set Site) := by
  have hc : Continuous (cellValue (P a) F) :=
    poly_continuous (U := reader (P a)) (h.continuous a) hF
  have hg : Continuous (gather (width (ℓ a)) (core m j) (cellValue (P a) F)) :=
    continuous_finsetSum _ fun _ _ => hc.comp (StatisticalMechanics.continuous_shift _)
  refine ⟨.of_continuous (continuous_const.mul hg),?_⟩
  have he : ℓ (a+j) = combine (core m j) (ℓ a) :=
    core_radius (ℓ := fun i => ℓ (a+i)) (fun i => h.grow _) j
  rw [he,width_combine,Nat.mul_comm]
  exact input_support hF hr m

include h in
theorem input_mean (hν : IsFreeBoundaryState betaChi ν)
    (hF : DependsOn F (box r : Set Site)) (hG : DependsOn G (box r : Set Site)) (a j : ℕ) :
    ∫ σ, |inputValue (P a) m (core m j) F σ-inputValue (P a) m (core m j) G σ| ∂ν.toMeasure ≤
      (box (extent m j)).card*∫ w, |F w-G w| ∂(q a).toMeasure := by
  let Z : (Site → B) → ℝ := fun w => |F w-G w|
  have hZ : DependsOn Z (box r : Set Site) :=
    fun _ _ e => congrArg abs (congrArg₂ (· - ·) (hF e) (hG e))
  let X := cellValue (P a) F
  let Y := cellValue (P a) G
  have hb {V : (Site → B) → ℝ} (hv : DependsOn V (box r : Set Site)) :
      IsBoundedObservable (cellValue (P a) V) :=
    .of_continuous (poly_continuous (U := reader (P a)) (h.continuous a) hv)
  have hi : ∫ σ, |(X-Y) σ| ∂ν.toMeasure ≤ ∫ w, Z w ∂(q a).toMeasure := by
    rw [← cell_mean (h.reported a) hZ]
    refine integral_mono (((hb hF).sub (hb hG)).integrable ν).abs ((hb hZ).integrable ν) fun σ => ?_
    change |(∫ w, F w ∂(reader (P a)).given σ)-(∫ w, G w ∂(reader (P a)).given σ)| ≤ _
    rw [← integral_sub (word_integrable hF _) (word_integrable hG _)]
    exact abs_integral_le_integral_abs
  have he (σ : Ω) :
      |inputValue (P a) m (core m j) F σ-inputValue (P a) m (core m j) G σ| =
      (box m).card*|gather (width (ℓ a)) (core m j) (X-Y) σ| := by
    unfold inputValue
    rw [← mul_sub,abs_mul,Nat.abs_cast]
    simp only [gather,Pi.sub_apply,sum_sub_distrib,X,Y]
  simp only [he]
  rw [integral_const_mul,← card_extent,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact (gather_mean hν ((hb hF).sub (hb hG)) _ _).trans
    (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))

/-- Growth per step, including the cost of gathering before entry. -/
def cost (m : ℕ) (D : ℝ) : ℝ := (width m:ℝ)^3*(1+D*D)+1

theorem cost_one (m : ℕ) (D : ℝ) : 1 ≤ cost m D :=
  le_add_of_nonneg_left (mul_nonneg (by positivity)
    (add_nonneg zero_le_one (mul_self_nonneg _)))

include h in
theorem start_charge (hν : IsFreeBoundaryState betaChi ν) {D : ℝ} (hD : 0 < D)
    (hc : ∀ i < n, Charge ν (width (ℓ i)) D (U i) (π i))
    (hF : DependsOn F (box r : Set Site)) (hG : DependsOn G (box r : Set Site)) (hr : r ≤ core m j)
    {i : ℕ} (hi : i < n+1) :
    ‖start m P U π a j F i-start m P U π a j G i‖ ≤
      D*(cost m D^(i-a)*∫ w, |F w-G w| ∂(q a).toMeasure) := by
  have hz : 0 ≤ ∫ w, |F w-G w| ∂(q a).toMeasure := integral_nonneg fun _ => abs_nonneg _
  have hpos := cost_one m D
  rcases Nat.lt_or_ge i (a+j+1) with hearly|hlate
  · rw [start_zero hearly,start_zero hearly,sub_self,norm_zero]
    exact mul_nonneg hD.le (mul_nonneg (pow_nonneg (zero_le_one.trans hpos) _) hz)
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hlate
  have he : i = a+j+l+1 := by omega
  clear hl
  subst i
  rw [start_active,start_active,show a+j+l+1-a = l+(j+1) by omega,pow_add,mul_assoc]
  obtain ⟨hX,hx⟩ := input_local h hF hr a
  obtain ⟨hY,hy⟩ := input_local h hG hr a
  have hw : (width m:ℝ)^3 ≤ cost m D := by
    refine (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (mul_self_nonneg D))).trans
      (le_add_of_nonneg_right zero_le_one)
  refine (hidden_charge h.course.steps h.course.removal hν hD hc hX hx hY hy
    (a := a+j) (l := l) (by omega)).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (integral_nonneg fun _ => abs_nonneg _)
    (pow_nonneg (zero_le_one.trans hpos) _)) hD.le
  · apply pow_le_pow_left₀ (by positivity)
    rw [box_card,Nat.cast_pow]
    exact le_add_of_nonneg_right zero_le_one
  · refine (input_mean h hν hF hG a j).trans (mul_le_mul_of_nonneg_right ?_ hz)
    have h₁ := width_extent m j
    unfold width at h₁
    rw [box_card,h₁,Nat.cast_pow,Nat.cast_pow,← pow_mul,Nat.mul_comm (j+1) 3,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hw _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source
end

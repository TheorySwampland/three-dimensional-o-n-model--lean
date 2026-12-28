module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Price
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Power
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.First

/-! Use the bridge from the finite sink back to the origin. This
orientation puts the two occupation marks in the order used by the
mixed coefficient. Its mass is the finite-volume two-point function,
whereas the separated numerator is priced in the full free state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Residence

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open NonGaussian Bridge Bridge.Arm
open Occupation (time time_bound time_measurable SeparatedCharge)
open ResidencePower (MarkedTime first second markedTime_of_law)
open scoped Topology

variable {β : ℝ} {Λ S E F : Finset Site} {m D : ℕ} {ρ B : ℝ}

theorem marked (hβ : 0 ≤ β)
    (a b : ↥Λ) (ha : a.val = 0) (hs : S ⊆ Λ) (hE : E ⊆ S) (hF : F ⊆ S)
    (hp : 0 < spinTwoPoint (freeLaw β Λ) b.val) (hm : Odd m) (hb : 1 ≤ B)
    (hc : ∀ l : ℕ, 1 ≤ l → l ≤ D → SeparatedCharge (freeState β) 0 b.val S m l
      (B * ((l:ℝ)^(-ρ))^m * spinTwoPoint (freeLaw β Λ) b.val)) :
    MarkedTime (freeLaw β Λ) b.val E F S m D ρ B := by
  let r := spinTwoPoint (freeLaw β Λ) b.val
  let G := freeGraph hβ Λ
  have ht : response G 1 b a = r := by
    rw [response_comm,freeGraph_response,ha]
    rfl
  let μ := Occupation.law G b a
  let P := ENNReal.ofReal r⁻¹ • μ
  have : IsFiniteMeasure P := by
    constructor
    rw [show P = ENNReal.ofReal r⁻¹ • μ from rfl,smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
  have read (f : History ↥Λ → ℝ) : (∫ u, f u ∂P) = (∫ u, f u ∂μ) / r := by
    rw [show P = ENNReal.ofReal r⁻¹ • μ from rfl,integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hmass : P.real Set.univ = 1 := by
    have hh := read (fun _ => 1)
    rw [integral_const,integral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
      Occupation.total_real,ht] at hh
    exact hh.trans (div_self hp.ne')
  let j := retract (Λ := Λ) (show (0:Site) ∈ Λ from ha ▸ a.property)
  have hj (x) (hx : x ∈ S) : (j x).val = x := retract_val _ (hs hx)
  let w := fun x => time (j x)
  have hl : NearLeg.MarkedLaw P w S m D ρ B := by
    refine ⟨fun x _ => time_measurable _,fun x _ => time_bound _,?_,?_⟩
    · intro x _
      refine le_trans (integral_mono_of_nonneg
        (Eventually.of_forall fun u => pow_nonneg (time_bound (j x) u).1 m)
        (integrable_const (1:ℝ))
        (Eventually.of_forall fun u => pow_le_one₀ (time_bound (j x) u).1
          (time_bound (j x) u).2)) ?_
      rw [integral_const,smul_eq_mul,mul_one,hmass]
      exact hb
    · intro l h₁ h₂ t ht' hd
      have hv (i) : (j (t i)).val = t i := hj _ (ht' i)
      have hw (i) : (j (t i)).val ∈ S := (hv i).symm ▸ ht' i
      have hd' : Pairwise fun i k => Dipole.Label.Far l (j (t i)).val (j (t k)).val := by
        intro i k h
        rw [hv,hv]
        exact hd h
      rw [read,div_le_iff₀ hp]
      refine Ratio.Window.odd_upper hβ b a (fun i => j (t i)) hm hw hd' ?_ ?_
      · have : 0 < B := zero_lt_one.trans_le hb
        have : 0 < r := hp
        positivity
      · intro X Y hx hy hz hsep
        rw [ha,mul_comm (evaluation b.val)]
        exact hc l h₁ h₂ X Y hx hy hz hsep
  refine markedTime_of_law hl hmass.le hE hF ?_ ?_
  · intro x hx
    rw [read,Occupation.first,pairResponse_comm,freeGraph_visitMoment hβ a b (j x) ha,
      hj _ hx,first,div_right_comm]
  intro x hx y hy
  have hu := Return.Visit.lower hβ b a (j y) (j x)
  rw [Return.Visit.integral_tilted,Return.Visit.finiteExcess,freeResponse,
    dite_eq_left ⟨b.property,a.property⟩,ht,ha,hj _ (hE hx),hj _ (hF hy)] at hu
  rw [read,le_div_iff₀ hp,second,sub_mul,div_right_comm,div_mul_cancel₀ _ hp.ne']
  rw [mul_comm r] at hu
  refine hu.trans_eq ?_
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem eventually_marked (hβ : 0 < β) (hE : E ⊆ S) (hF : F ⊆ S)
    (hm : Odd m) (hb : 1 ≤ B) (b : Site)
    (hc : ∀ l : ℕ, 1 ≤ l → l ≤ D → SeparatedCharge (freeState β) 0 b S m l
      (B * ((l:ℝ)^(-ρ))^m * twoPoint (freeState β) b)) :
    ∀ᶠ n : ℕ in atTop, MarkedTime (freeLaw β (box n)) b E F S m D ρ (2*B) := by
  have ht : Tendsto (fun n => spinTwoPoint (freeLaw β (box n)) b)
      atTop (𝓝 (twoPoint (freeState β) b)) :=
    ((continuous_spinTwoPoint 2 b).tendsto _).comp (tendsto_freeLaw hβ.le eventually_subset_box)
  have hp : 0 < twoPoint (freeState β) b := spinTwoPoint_pos hβ _
  filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hp)),
    eventually_subset_box (insert 0 (insert b S))] with n hn hs
  change twoPoint (freeState β) b / 2 < spinTwoPoint (freeLaw β (box n)) b at hn
  have he : b ∈ box n := hs (by simp)
  refine marked hβ.le ⟨0,hs (by simp)⟩ ⟨b,he⟩ rfl
    (fun x hx => hs (by simp [hx])) hE hF ((half_pos hp).trans hn) hm (by linarith)
    fun l hl hd X Y hu hv hs' hf => (hc l hl hd X Y hu hv hs' hf).trans ?_
  have hB : 0 ≤ B := zero_le_one.trans hb
  linarith only [mul_le_mul_of_nonneg_left hn.le (show 0 ≤ B * ((l:ℝ)^(-ρ))^m by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Residence

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Decay
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Low
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Decay
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path.Reading

/-! Move the low part of a cluster along a ready path. At its own
scale the cost beyond the cluster is a fixed exponent, whatever the cutoff.
Before that scale the cutoff may enter the exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {T : ℝ} {k p q : ℕ}

def bandGrowth (T : ℝ) : ℕ := ⌈T⌉₊+3

private theorem column_growth (V : Spectrum s T) {e : ℝ} (j : Band.EnergyIndex v T e) :
    ((columnLabel V e j).growth:ℝ) ≤ e+2 ∧ (columnLabel V e j).growth+1 ≤ bandGrowth T := by
  have he := Band.level_range (Band.level_mem j)
  have hg : (columnLabel V e j).growth = ⌈e⌉₊+1 := by
    rw [Label.growth]
    change ⌈|e|⌉₊+1 = _
    rw [abs_of_nonneg he.1]
  rw [hg]
  constructor
  · push_cast
    linarith [Nat.ceil_lt_add_one he.1]
  · have := Nat.ceil_mono he.2
    unfold bandGrowth
    omega

theorem low_walk (h : Available s) (V : Spectrum s T) (D k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∃ C ≥ (0:ℝ), ∀ (u : Site) (x : Test) (n l t : ℕ), t ≤ l → l ≤ n → Band.Path.Ready m D u t →
      amount v M k p (Product.representative a M (Band.Path.walk s u t (V.low x))) ≤
          C*lowSize a M V (((posterior s)^l) x)*(b^bandGrowth T)^(n-t) ∧
        (t = l → amount v M k p (Product.representative a M (Band.Path.walk s u t (V.low x))) ≤
          C*lowSize a M V (((posterior s)^l) x)*(b^3)^(n-l)) := by
  have hb := base_one v
  have hb₀ := zero_lt_one.trans hb
  obtain ⟨l₀,j₀,hj₀,C₀,hC₀,hrep⟩ := rep_amount a M V h.1 k hp
  choose C₁ hC₁ h₁ using fun (e : ℝ) (j : Band.EnergyIndex v T e) =>
    walk_growth a M h (columnLabel V e j) D l₀ hj₀
  have hdecay (e : ℝ) : ∃ C ≥ (0:ℝ), e ≤ T → ∀ (n : ℕ) (x : Test),
      levelSize a M V e (((posterior s)^n) x) ≤ C*(b^(1-e))^n*levelSize a M V e x := by
    by_cases he : e ≤ T
    · obtain ⟨C,hC,hc⟩ := level_decay a M V h.1 he
      exact ⟨C,hC,fun _ => hc⟩
    · exact ⟨0,le_rfl,fun h => (he h).elim⟩
  choose C₂ hC₂ h₂ using hdecay
  let N : ℝ := (Jet.box (Fin r) M).card
  let F (e : ℝ) := C₂ e*(N*∑ j : Band.EnergyIndex v T e, C₁ e j)
  have hF (e) : 0 ≤ F e := mul_nonneg (hC₂ e) (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun j _ => hC₁ e j))
  refine ⟨C₀*∑ e ∈ Band.levels v T, F e,mul_nonneg hC₀ (sum_nonneg fun e _ => hF e),?_⟩
  intro u x n l t ht hl hr
  let X := lowSize a M V (((posterior s)^l) x)
  have hX : 0 ≤ X := lowSize_nonneg ..
  let σ := (Product.exists_section a M).choose
  let y (e : ℝ) (j : Band.EnergyIndex v T e) := V.entry a M j (((posterior s)^n) x)
  let z (e : ℝ) (j : Band.EnergyIndex v T e) :=
    Product.representative a M (Band.Path.walk s u t ((columnLabel V e j).input n))
  have hz : Product.representative a M (Band.Path.walk s u t (V.low x)) =
      Product.representative a M (∑ e ∈ Band.levels v T, ∑ j, σ (y e j) • z e j) := by
    apply Product.representative_congr
    refine (((low_agrees_input a M V n x).map (linear (S (Digit.Hole.residue m t u)))).map
      ((posterior s)^t)).trans fun J => ?_
    simp only [lowInput,map_sum,map_smul,evaluate_smul,map_mul]
    refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
    congr 1
    exact (Product.representative_agrees a M _ J).symm
  have hmain (G : ℝ) (hG : 0 ≤ G)
      (hg : ∀ (e : ℝ) (j : Band.EnergyIndex v T e),
        (b^(1-e))^(n-l)*(b^(columnLabel V e j).growth)^(n-t) ≤ G) :
      amount v M k p (Product.representative a M (Band.Path.walk s u t (V.low x))) ≤
        C₀*(∑ e ∈ Band.levels v T, F e)*X*G := by
    rw [hz]
    refine (hrep _).trans ?_
    rw [mul_assoc C₀,mul_assoc C₀,sum_mul,sum_mul]
    refine mul_le_mul_of_nonneg_left ?_ hC₀
    refine (amount_total M hj₀ _ _).trans (sum_le_sum fun e he => ?_)
    refine (amount_total M hj₀ _ _).trans ?_
    have heT : e ≤ T := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact (Band.modeDegree_range v T i).2
    have hq : levelSize a M V e (((posterior s)^n) x) ≤ C₂ e*(b^(1-e))^(n-l)*X := by
      have h₃ := h₂ e heT (n-l) (((posterior s)^l) x)
      rw [← mul_apply_eq_comp,← pow_add,Nat.sub_add_cancel hl] at h₃
      exact h₃.trans (mul_le_mul_of_nonneg_left (levelSize_le a M V he _)
        (mul_nonneg (hC₂ e) (by positivity)))
    have hterm (j : Band.EnergyIndex v T e) :
        amount v M l₀ j₀ (σ (y e j) • z e j) ≤ C₂ e*N*C₁ e j*X*G := by
      refine (amount_scalar M hj₀ _ _).trans ?_
      let d := ∑ c ∈ Jet.box (Fin r) M, |coeff c (σ (y e j))|
      have hd₀ : 0 ≤ d := sum_nonneg fun _ _ => abs_nonneg _
      have hd : d ≤ C₂ e*(b^(1-e))^(n-l)*X := by
        refine le_trans ?_ hq
        exact single_le_sum (f := fun j : Band.EnergyIndex v T e => ∑ c ∈ Jet.box (Fin r) M,
          |Product.coordinate a M c (V.entry a M j (((posterior s)^n) x))|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ j)
      calc
        _ ≤ N*(C₂ e*(b^(1-e))^(n-l)*X)*(C₁ e j*(b^(columnLabel V e j).growth)^(n-t)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
            (h₁ e j u n t (ht.trans hl) hr) (amount_nonneg ..)
            (mul_nonneg (Nat.cast_nonneg _) (hd₀.trans hd))
        _ = C₂ e*N*C₁ e j*X*((b^(1-e))^(n-l)*(b^(columnLabel V e j).growth)^(n-t)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hg e j) (by
          have := hC₂ e; have := hC₁ e j; positivity)
    refine (sum_le_sum fun j _ => hterm j).trans_eq ?_
    simp only [F,mul_sum,sum_mul]
    exact sum_congr rfl fun j _ => by ring
  constructor
  · refine hmain _ (by positivity) fun e j => ?_
    obtain ⟨_,hg⟩ := column_growth V j
    have he := (Band.level_range (Band.level_mem j)).1
    have h₃ : (b^(1-e))^(n-l) ≤ b^(n-t) :=
      (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hb.le
        (by linarith : 1-e ≤ 1)) _).trans (by
          rw [Real.rpow_one]
          exact pow_le_pow_right₀ hb.le (by omega))
    calc
      _ ≤ b^(n-t)*(b^(columnLabel V e j).growth)^(n-t) :=
        mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ = (b^((columnLabel V e j).growth+1))^(n-t) := by rw [pow_succ,mul_pow]; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hb.le hg) _
  · intro htl
    subst htl
    refine hmain _ (by positivity) fun e j => ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [← Real.rpow_natCast,← Real.rpow_add hb₀,← Real.rpow_natCast b 3]
    refine Real.rpow_le_rpow_of_exponent_le hb.le ?_
    have := (column_growth V j).1
    push_cast
    linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end

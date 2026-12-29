module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Cluster
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Low
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Output.Power

/-! The low part of a test propagated for the remaining depth costs a
fixed exponent beyond the growth of the test itself. The exponent does not
depend on the cutoff of the band. -/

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

variable {T : ℝ} {k p : ℕ}

def levelSize (V : Spectrum s T) (e : ℝ) (x : Test) : ℝ :=
  ∑ i : Band.EnergyIndex v T e, ∑ c ∈ Jet.box (Fin r) M,
    |Product.coordinate a M c (V.entry a M i x)|

theorem levelSize_nonneg (V : Spectrum s T) (e : ℝ) (x : Test) : 0 ≤ levelSize a M V e x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem levelSize_le (V : Spectrum s T) {e : ℝ} (he : e ∈ Band.levels v T) (x : Test) :
    levelSize a M V e x ≤ lowSize a M V x :=
  single_le_sum (f := fun e => levelSize a M V e x) (fun _ _ => levelSize_nonneg ..) he

/-- Only the component at the same energy contributes to its own readings. -/
def levelPart (V : Spectrum s T) (e : ℝ) (x : Test) : Test :=
  ∑ i : Band.EnergyIndex v T e,
    (Product.exists_section a M).choose (V.entry a M i x) • (V.layer e).column i

private theorem entry_exact (V : Spectrum s T) {f : ℝ} (i j : Band.EnergyIndex v T f) :
    V.entry a M i ((V.layer f).column j) = if i = j then 1 else 0 := by
  change a.eval M ((V.dual f).row i ((V.layer f).column j)) = _
  rw [(V.dual f).exact_column]
  split
  · exact map_one _
  · exact map_zero _

private theorem entry_distinct (V : Spectrum s T) {e f : ℝ} (h : f ≠ e)
    (i : Band.EnergyIndex v T f) (j : Band.EnergyIndex v T e) :
    V.entry a M i ((V.layer e).column j) = 0 := by
  change a.eval M ((V.dual f).row i ((V.layer e).column j)) = _
  rw [(V.dual f).distinct (V.layer e) h,map_zero]

private theorem levelPart_entry (V : Spectrum s T) {e f : ℝ} (x : Test) (i : Band.EnergyIndex v T f) :
    V.entry a M i (levelPart a M V e x) = if f = e then V.entry a M i x else 0 := by
  have hs : V.entry a M i (levelPart a M V e x) = ∑ j : Band.EnergyIndex v T e,
      V.entry a M j x * V.entry a M i ((V.layer e).column j) := by
    rw [levelPart,Band.Spectrum.entry,map_sum,map_sum]
    refine sum_congr rfl fun j _ => (entry_column a M V i j _).trans ?_
    rw [(Product.exists_section a M).choose_spec]
  rw [hs]
  by_cases h : f = e
  · subst h
    simp only [entry_exact,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
  · simp only [entry_distinct a M V h,mul_zero,sum_const_zero,h,ite_false]

private theorem entry_congr_power (V : Spectrum s T) {e : ℝ} {x y : Test}
    (h : ∀ i : Band.EnergyIndex v T e, V.entry a M i x = V.entry a M i y) (n : ℕ)
    (i : Band.EnergyIndex v T e) :
    V.entry a M i (((posterior s)^n) x) = V.entry a M i (((posterior s)^n) y) := by
  induction n generalizing i with
  | zero => simpa only [pow_zero,one_apply_eq_self] using h i
  | succ n ih => simp only [pow_succ',mul_apply_eq_comp,V.motion,ih]

private theorem coordinate_bound (V : Spectrum s T) (e : ℝ) :
    ∃ k p : ℕ, 2 ≤ p ∧ ∃ C ≥ (0:ℝ), ∀ x : Test,
      levelSize a M V e x ≤ C*amount v M k p (Product.representative a M x) := by
  have hG : Band.Path.Priced v M (fun y : Test => ∑ i : Band.EnergyIndex v T e,
      ∑ c ∈ Jet.box (Fin r) M, ‖Product.coordinate a M c (V.entry a M i y)‖) :=
    Band.Path.Priced.sum fun i _ => Band.Path.Priced.sum fun c _ => V.entry_priced a M i _
  obtain ⟨k,p,hp,C,hC,h⟩ := hG
  refine ⟨k,p,hp,C,hC,fun x => (le_of_eq ?_).trans (h (Product.representative a M x))⟩
  refine sum_congr rfl fun i _ => sum_congr rfl fun c _ => ?_
  rw [← Real.norm_eq_abs]
  exact congrArg (fun z => ‖Product.coordinate a M c z‖)
    ((Product.representative_agrees a M x).scalar ((V.dual e).row i)).symm

theorem level_decay (V : Spectrum s T) (hs : ShiftedTail v) {e : ℝ} (he : e ≤ T) :
    ∃ C ≥ (0:ℝ), ∀ (n : ℕ) (x : Test),
      levelSize a M V e (((posterior s)^n) x) ≤ C*(b^(1-e))^n*levelSize a M V e x := by
  have hb := base_one v
  have hb₀ := zero_lt_one.trans hb
  have hm : 1 ≤ m := by
    have h : 2 < width m := by exact_mod_cast v.wide
    unfold width at h
    omega
  obtain ⟨k,p,hp,C,hC,h⟩ := coordinate_bound a M V e
  obtain ⟨N,l,j,hj,C₁,hC₁,h₁⟩ := Product.pathInput_bound V a M hs (γ := e) he 2 k hp
  obtain ⟨D,hD,hd,_⟩ := forced_sum (inv_nonneg.mpr hb₀.le) zero_lt_one
    (by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hb) N
  let Z := ∑ i : Band.EnergyIndex v T e, amount v M l j ((V.layer e).column i)
  have hZ : 0 ≤ Z := sum_nonneg fun _ _ => amount_nonneg ..
  let c₀ : ℝ := (Jet.box (Fin r) M).card
  refine ⟨C*(D*(C₁*(c₀*Z))),by positivity,fun n x => ?_⟩
  let y := levelPart a M V e x
  have hy : levelSize a M V e (((posterior s)^n) x) = levelSize a M V e (((posterior s)^n) y) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun c _ => ?_
    rw [entry_congr_power a M V (x := x) (y := y)
      (fun i => by rw [levelPart_entry,ite_eq_left rfl]) n i]
  have ha : V.Above a M e y := fun f hf i => by
    rw [levelPart_entry,ite_eq_right hf.ne]
  have hu : amount v M l j y ≤ c₀*Z*levelSize a M V e x := by
    refine (amount_total M hj _ _).trans ?_
    rw [levelSize,mul_sum]
    refine sum_le_sum fun i _ => (amount_scalar M hj _ _).trans ?_
    have hi : amount v M l j ((V.layer e).column i) ≤ Z :=
      single_le_sum (f := fun i => amount v M l j ((V.layer e).column i))
        (fun _ _ => amount_nonneg ..) (mem_univ i)
    refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
    rw [mul_right_comm]
    rfl
  have hn := (le_add_of_nonneg_left (amount_nonneg ..)).trans
    (h₁ 0 n y (Product.ready_origin hm n) ha)
  rw [Product.walk_origin] at hn
  have hr : pathRate m e N n ≤ D*(b^(1-e))^n := by
    have hq := hd n
    rw [mul_one] at hq
    have he' : b^(-e) = b⁻¹*b^(1-e) := by
      rw [← Real.rpow_neg_one,← Real.rpow_add hb₀]
      congr 1
      ring
    rw [pathRate,he',mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hq (by positivity)
  rw [hy]
  calc
    _ ≤ C*(D*(b^(1-e))^n*(C₁*(c₀*Z*levelSize a M V e x))) :=
      (h _).trans (mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul hr
        (mul_le_mul_of_nonneg_left hu hC₁) (mul_nonneg hC₁ (amount_nonneg ..)) (by positivity))) hC)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end

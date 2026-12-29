module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Green
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Size
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Decay.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Series.Bound

/-! Sum the high-band Green orbit using its geometric moment majorant.
The finite calibrated correction then controls the Green operator on
the entire regular letter space. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Reference MeasureTheory Meet.Reading
open Letter.Packet Letter.Packet.Field
open Letter.Period.Local.Control (Bound size_smul size_sub)
open Orbit.Moment (size size_nonneg)
open Orbit.Insertion.Variation (size_add)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ d T : ℝ} {m : ℕ} (v : Model Q Δ m A)
    {U : EnergyIndex v T d → regular v.fixed}
    {G : Module.End ℝ (regular v.fixed)}

private theorem size_rescale (hd : d ≤ T) (k p n : ℕ) (x : regular v.fixed) :
    size v.fixed k p (((atEnergy d v)^n) x).val ≤
      size v.fixed k p (((atEnergy T v)^n) x).val := by
  let c := (width m:ℝ)^(d-T)
  have hw : 1 < (width m:ℝ) := one_lt_two.trans v.wide
  have hc : 0 ≤ c := Real.rpow_nonneg (zero_le_one.trans hw.le) _
  have hc' : c ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hw.le (sub_nonpos.mpr hd)).trans_eq (Real.rpow_zero _)
  have he : atEnergy d v = c • atEnergy T v := atEnergy_scale v d T
  rw [he,smul_pow,LinearMap.smul_apply,size_smul,Real.norm_of_nonneg (pow_nonneg hc n)]
  exact mul_le_of_le_one_left (size_nonneg ..) (pow_le_one₀ hc hc')

theorem green_high_bound (hT : 3 ≤ T) (hd : d ≤ T) (ho : Outer v T)
    (h : Letter.Center.Splits (atEnergy d v) U (row (energyReadings (d := d) v T)) G)
    (k p : ℕ) (hp : 2 ≤ p) :
    ∃ l r : ℕ, p ≤ r ∧ ∃ C ≥ (0:ℝ), ∀ x, readings v T x = 0 →
      size v.fixed k p (G x).val ≤ C * size v.fixed l r x.val := by
  obtain ⟨l,r,hr,C,ρ,hC,hρ,hρ',hb⟩ := size_decay v hT k p hp
  refine ⟨l,r,hr,C*(1-ρ)⁻¹,mul_nonneg hC (inv_nonneg.mpr (sub_nonneg.mpr hρ'.le)),fun x hx => ?_⟩
  let a := atEnergy_high_absolute v hT hd x hx
  rw [green_eq_total v hT hd ho h x hx]
  have hs := ((summable_geometric_of_lt_one hρ.le hρ').mul_left C).mul_right
    (size v.fixed l r x.val)
  refine (a.size_le k p hp).trans ?_
  calc
    _ ≤ ∑' n : ℕ, C*ρ^n*size v.fixed l r x.val :=
      (a k p hp).tsum_le_tsum (fun n => (size_rescale v hd k p n x).trans (hb n x hx)) hs
    _ = _ := by rw [tsum_mul_right,tsum_mul_left,tsum_geometric_of_lt_one hρ.le hρ']

private theorem size_finset {ι : Type*} (I : Finset ι) (f : ι → regular v.fixed)
    (k p : ℕ) (hp : 2 ≤ p) :
    size v.fixed k p (∑ i ∈ I, f i).val ≤ ∑ i ∈ I, size v.fixed k p (f i).val := by
  have hz : size v.fixed k p (0 : regular v.fixed).val = 0 := by
    rw [← zero_smul ℝ (0 : regular v.fixed),size_smul,norm_zero,zero_mul]
  exact Finset.le_sum_of_subadditive (fun x : regular v.fixed => size v.fixed k p x.val)
    hz.le (size_add k hp) I f

theorem green_bound (hT : 3 ≤ T) (hd : d ≤ T) (ho : Outer v T) (hi : Inner v T)
    (h : Letter.Center.Splits (atEnergy d v) U (row (energyReadings (d := d) v T)) G)
    (k p : ℕ) (hp : 2 ≤ p) :
    Bound (fun x => size v.fixed k p (G x).val) := by
  let J := readings v T
  choose e he using fun i : ModeIndex Q Δ T => readings_onto v T hi (Pi.single i 1)
  let R (x : regular v.fixed) := ∑ i, J x i • e i
  have hJ (x : regular v.fixed) : J (x-R x) = 0 := by
    rw [map_sub]
    funext j
    change J x j - (readings v T (∑ i, J x i • e i)) j = 0
    simp [map_sum,map_smul,he,Pi.single_apply,smul_eq_mul,mul_ite]
  have hrow (i : ModeIndex Q Δ T) : Bound (fun x => ‖J x i‖) :=
    (show Bound (fun x => ‖J x‖) from readings_controlled v T).mono
      (fun x => norm_le_pi_norm (J x) i)
  have hR (F : Module.End ℝ (regular v.fixed)) (l r : ℕ) (hr : 2 ≤ r) :
      Bound (fun x => size v.fixed l r (F (R x)).val) := by
    refine (Bound.sum (I := Finset.univ) (fun i _ =>
      (hrow i).smul (size_nonneg v.fixed l r (F (e i)).val))).mono fun x => ?_
    simp only [R,map_sum,map_smul]
    refine (size_finset v Finset.univ (fun i => J x i • F (e i)) l r hr).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ => by rw [size_smul,mul_comm]
  obtain ⟨l,r,hr,C,hC,hhigh⟩ := green_high_bound v hT hd ho h k p hp
  have hr' : 2 ≤ r := hp.trans hr
  have hid : Bound (fun x : regular v.fixed => size v.fixed l r x.val) :=
    ⟨l,r,hr',1,zero_le_one,fun x => by rw [one_mul]⟩
  have hsub : Bound (fun x : regular v.fixed => size v.fixed l r (x-R x).val) :=
    (hid.add (hR LinearMap.id l r hr')).mono fun x => size_sub l hr' x (R x)
  have hcomplement : Bound (fun x : regular v.fixed => size v.fixed k p (G (x-R x)).val) :=
    (hsub.smul hC).mono fun x => hhigh (x-R x) (hJ x)
  refine (hcomplement.add (hR G k p hp)).mono fun x => ?_
  have hx : G (x-R x) + G (R x) = G x := by rw [← map_add,sub_add_cancel]
  simpa only [hx] using size_add k hp (G (x-R x)) (G (R x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end

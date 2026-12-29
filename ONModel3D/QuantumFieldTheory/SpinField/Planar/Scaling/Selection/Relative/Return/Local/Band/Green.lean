module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Level
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Level
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Decay
import Mathlib.Tactic.Abel

/-! The Green operator at an observed energy is a two-sided inverse on
the complement of its neutral modes. On the common high-energy kernel
it sums the actual reverse orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Reference Meet.Reading Meet.Reading.Orbit Filter
open Letter.Packet Letter.Packet.Field
open Module
open MeasureTheory
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A) {d T : ℝ}

theorem energyReadings_invariant (hT : 3 ≤ T) (ho : Outer v T) (x : regular v.fixed) :
    energyReadings (d := d) v T (atEnergy d v x) = energyReadings (d := d) v T x := by
  funext i
  change readings v T (atEnergy d v x) i.val = readings v T x i.val
  rw [readings_atEnergy v hT ho,i.property,sub_self,Real.rpow_zero,one_mul]

theorem atEnergy_high_absolute (hT : 3 ≤ T) (hd : d ≤ T) (x : regular v.fixed)
    (hx : readings v T x = 0) : Absolute (fun n : ℕ => ((atEnergy d v)^n) x) :=
  absolute_lower v hd x (absolute v hT x hx)

theorem atEnergy_fixed_eq_zero (hT : 3 ≤ T) (hd : d ≤ T) (ho : Outer v T) (x : regular v.fixed)
    (hx : energyReadings (d := d) v T x = 0) (hp : atEnergy d v x = x) : x = 0 := by
  have hw : (1:ℝ) < width m := one_lt_two.trans v.wide
  have hmono : StrictMono (fun t : ℝ => (width m:ℝ)^t) :=
    fun _ _ ht => Real.rpow_lt_rpow_of_exponent_lt hw ht
  have hj : readings v T x = 0 := by
    funext i
    by_cases hi : modeDegree v T i = d
    · exact congrFun hx ⟨i,hi⟩
    · have hr := readings_atEnergy (d := d) v hT ho x i
      rw [hp] at hr
      by_contra hz
      have hmul : (1:ℝ) * readings v T x i =
          (width m:ℝ)^(d-modeDegree v T i) * readings v T x i := by
        rw [one_mul]
        exact hr
      have hpow := mul_right_cancel₀ hz hmul
      exact hi (sub_eq_zero.mp (hmono.injective ((Real.rpow_zero _).trans hpow).symm)).symm
  have hpowers (n : ℕ) : ((atEnergy d v)^n) x = x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,hp]
  have hs := (atEnergy_high_absolute v hT hd x hj).summable.tendsto_atTop_zero
  simp only [hpowers] at hs
  exact Subtype.ext (tendsto_nhds_unique tendsto_const_nhds hs)

private theorem energy_solution_eq (hT : 3 ≤ T) (hd : d ≤ T) (ho : Outer v T)
    {x y : regular v.fixed} (hJ : energyReadings (d := d) v T x = energyReadings v T y)
    (hP : x - atEnergy d v x = y - atEnergy d v y) : x = y := by
  apply sub_eq_zero.mp
  refine atEnergy_fixed_eq_zero v hT hd ho (x-y) (by rw [map_sub,hJ,sub_self]) ?_
  rw [map_sub]
  calc
    atEnergy d v x - atEnergy d v y =
        (x-y) - ((x - atEnergy d v x) - (y - atEnergy d v y)) := by abel
    _ = x-y := by rw [hP,sub_self,sub_zero]

variable {U : EnergyIndex v T d → regular v.fixed}
    {G : Module.End ℝ (regular v.fixed)}

theorem green_sub (hT : 3 ≤ T) (hd : d ≤ T) (ho : Outer v T)
    (h : Letter.Center.Splits (atEnergy d v) U (row (energyReadings (d := d) v T)) G)
    (x : regular v.fixed) :
    G (x - atEnergy d v x) = x - ∑ i, energyReadings (d := d) v T x i • U i := by
  let P := atEnergy d v
  let J := energyReadings (d := d) v T
  change G (x - P x) = x - ∑ i, J x i • U i
  have hz : J (x - P x) = 0 := by rw [map_sub,energyReadings_invariant v hT ho,sub_self]
  have hpin (i j) : J (U j) i = if i = j then 1 else 0 := h.pin i j
  have hG : G (x - P x) - P (G (x - P x)) = x - P x := by
    calc
      _ = (x-P x) - ∑ i, row J i (x-P x) • U i := h.inverse _
      _ = x - P x := by
        have hzero (i) : row J i (x-P x) = 0 := congrFun hz i
        simp only [hzero,zero_smul,Finset.sum_const_zero,sub_zero]
  apply energy_solution_eq v hT hd ho
  · funext i
    have hzero : J (G (x - P x)) i = 0 := h.complement i _
    rw [hzero,map_sub,map_sum,Pi.sub_apply,Finset.sum_apply]
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    change 0 = J x i - ∑ j, J x j * J (U j) i
    simp [hpin,mul_ite]
  · change G (x-P x) - P (G (x-P x)) = _
    rw [hG]
    simp only [map_sub,map_sum,map_smul,h.fixed]
    abel

theorem green_mode (hT : 3 ≤ T) (hd : d ≤ T) (ho : Outer v T)
    (h : Letter.Center.Splits (atEnergy d v) U (row (energyReadings (d := d) v T)) G)
    (i : EnergyIndex v T d) : G (U i) = 0 := by
  apply energy_solution_eq v hT hd ho
  · funext j
    rw [map_zero]
    exact h.complement j _
  · simpa [h.pin,ite_smul] using h.inverse (U i)

theorem green_eq_total (hT : 3 ≤ T) (hd : d ≤ T) (ho : Outer v T)
    (h : Letter.Center.Splits (atEnergy d v) U (row (energyReadings (d := d) v T)) G)
    (x : regular v.fixed) (hx : readings v T x = 0) :
    G x = (atEnergy_high_absolute v hT hd x hx).total := by
  let P := atEnergy d v
  let J := energyReadings (d := d) v T
  let ha := atEnergy_high_absolute v hT hd x hx
  change G x = ha.total
  have hjx : J x = 0 := funext fun i => congrFun hx i.val
  have hz (n : ℕ) : J ((P^n) x) = 0 := by
    induction n with
    | zero => exact hjx
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,energyReadings_invariant v hT ho,ih]
  have ht : (P ha.total).val = ∑' n : ℕ, ((P^(n+1)) x).val := by
    refine ((atEnergy_extends v d).sum ha).tsum_eq.symm.trans (tsum_congr fun n => ?_)
    rw [pow_succ',mul_apply_eq_comp]
  have hG : G x - P (G x) = x := by
    calc
      _ = x - ∑ i, row J i x • U i := h.inverse x
      _ = x := by
        have hzero (i) : row J i x = 0 := congrFun hjx i
        simp only [hzero,zero_smul,Finset.sum_const_zero,sub_zero]
  apply energy_solution_eq v hT hd ho
  · rw [ha.killed (energyReadings_controlled v T) hz]
    exact funext fun i => h.complement i x
  · change G x - P (G x) = _
    rw [hG]
    symm
    apply Subtype.ext
    rw [Submodule.coe_sub,ht,← ha.sum.tsum_eq,ha.summable.tsum_eq_zero_add,add_sub_cancel_right]
    rfl

theorem green_hasSum (hT : 3 ≤ T) (hd : d ≤ T) (ho : Outer v T)
    (h : Letter.Center.Splits (atEnergy d v) U (row (energyReadings (d := d) v T)) G)
    (x : regular v.fixed) (hx : readings v T x = 0) :
    HasSum (fun n : ℕ => (((atEnergy d v)^n) x).val) (G x).val := by
  rw [green_eq_total v hT hd ho h x hx]
  exact (atEnergy_high_absolute v hT hd x hx).sum

theorem dual_split (hT : 3 ≤ T) (hd : d ≤ T) (ho : Outer v T)
    (h : Letter.Center.Splits (atEnergy d v) U (Letter.Packet.row (energyReadings (d := d) v T)) G) :
    Letter.Center.Splits (Dual.transpose (atEnergy d v)) (Letter.Packet.row (energyReadings (d := d) v T))
      (fun i => Dual.eval ℝ (regular v.fixed) (U i)) (Dual.transpose G) := by
  let P := atEnergy d v
  let J := energyReadings (d := d) v T
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    apply LinearMap.ext
    intro x
    exact congrFun (energyReadings_invariant v hT ho x) i
  · intro i j
    change Letter.Packet.row J j (U i) = if i = j then 1 else 0
    rw [h.pin j i]
    by_cases hij : i = j
    · subst j
      rfl
    · rw [ite_eq_right (Ne.symm hij),ite_eq_right hij]
  · intro i z
    change z (G (U i)) = 0
    rw [green_mode v hT hd ho h i,map_zero]
  · intro z
    apply LinearMap.ext
    intro x
    change z (G x) - z (G (P x)) = z x - (∑ i, z (U i) • Letter.Packet.row J i) x
    have hz := congrArg z (green_sub v hT hd ho h x)
    simpa only [P,J,Letter.Packet.row,LinearMap.comp_apply,LinearMap.proj_apply,map_sub,
      map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm] using hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end

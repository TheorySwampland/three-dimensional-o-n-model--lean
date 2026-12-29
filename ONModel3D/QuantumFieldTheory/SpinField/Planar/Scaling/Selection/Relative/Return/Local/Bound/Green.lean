module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Green
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Limit

/-! The energy Green operator preserves control by spatial weights and moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference Meet.Reading Meet.Reading.Orbit Filter
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Inner Outer)
open Letter.Period.Local.Control (Bound bound_norm of_limit)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {he : Outer v} {U : EnergyIndex v d → regular v.fixed}
    {G : Module.End ℝ (regular v.fixed)}

theorem green_bound (hd : d ≤ 3) (hi : Inner v)
    (h : Letter.Center.Splits (atEnergy d v) U (row (energyReadings (d := d) he)) G)
    (k p : ℕ) (hp : 2 ≤ p) :
    Bound (fun x => Moment.size v.fixed k p (G x).val) := by
  let J := readings he
  choose e he' using fun i : ModeIndex Q Δ => readings_onto he hi (Pi.single i 1)
  let R : Module.End ℝ (regular v.fixed) := ∑ i, (row J i).smulRight (e i)
  have hR (x : regular v.fixed) : R x = ∑ i, J x i • e i := by
    rw [LinearMap.sum_apply]
    rfl
  have hJ (x : regular v.fixed) : J (x - R x) = 0 := by
    rw [map_sub, hR, map_sum]
    funext j
    change J x j - (∑ i, readings he (J x i • e i)) j = 0
    simp [map_smul, he', Pi.single_apply, smul_eq_mul, mul_ite]
  have hrow (i : ModeIndex Q Δ) : Bound (fun x => ‖J x i‖) :=
    (show Bound (fun x => ‖J x‖) from readings_controlled he).mono
      fun x => norm_le_pi_norm (J x) i
  have hb (T : Module.End ℝ (regular v.fixed)) :
      Bound (fun x => ‖(T (R x)).val‖) := by
    refine (Bound.sum (I := Finset.univ) (fun i _ =>
      (hrow i).smul (norm_nonneg (T (e i)).val))).mono fun x => ?_
    simp only [hR, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by rw [norm_smul, mul_comm])
  have hsub : Bound (fun x : regular v.fixed => ‖(x - R x).val‖) :=
    (bound_norm.add (hb LinearMap.id)).mono fun x => norm_sub_le _ _
  let P := atEnergy d v
  obtain ⟨C,hC⟩ := atEnergy_extends v d
  have hpow (n : ℕ) (x : regular v.fixed) : ((P^n) x).val = (C^n) x.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← hC, ih]
  let H : ℕ → Module.End ℝ (regular v.fixed) := fun n =>
    (∑ j ∈ Finset.range n, P^j).comp (LinearMap.id - R) + G.comp R
  have hH (n : ℕ) (x : regular v.fixed) :
      (H n x).val = (∑ j ∈ Finset.range n, ((P^j) (x - R x)).val) + (G (R x)).val := by
    simp only [H, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.sum_apply, Submodule.coe_add, Submodule.coe_sum]
  apply of_limit (U := H) _ _ k p hp
  · intro n
    have hbpow (j : ℕ) : Bound (fun x => ‖((P^j) (x - R x)).val‖) := by
      refine (hsub.smul (norm_nonneg (C^j))).mono fun x => ?_
      rw [hpow]
      exact (C^j).le_opNorm _
    refine ((Bound.sum (I := Finset.range n) (fun j _ => hbpow j)).add (hb G)).mono
      fun x => ?_
    rw [hH]
    exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
  · intro x
    have ht := (green_hasSum hd h (x - R x) (hJ x)).tendsto_sum_nat.add_const (G (R x)).val
    have hsum : (G (x - R x)).val + (G (R x)).val = (G x).val := by
      rw [← Submodule.coe_add, ← map_add, sub_add_cancel]
    simpa only [hH, hsum] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end

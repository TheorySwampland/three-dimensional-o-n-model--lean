module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Bound.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Green.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Bound

/-! Every coefficient of the actual normalized local projection is
controlled by a weighted moment of the observed test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Reference Meet.Reading Meet.Reading.Orbit MvPowerSeries Finset
open Reference.Action Reference.Action.Series
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period.Local.Control (Bound)
open LocalTest (regular)
open MeasureTheory
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d T : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {z : Frame s T d}

namespace Rows

variable (p : Rows z)

theorem controlled (hT : 3 ≤ T) (hd : d ≤ T) (ho : Outer v T) (hi : Inner v T)
    (i : EnergyIndex v T d) (a : Fin r →₀ ℕ) :
    Controlled (p.coefficient i a) := by
  obtain ⟨U,G,h⟩ := energy_split v hT hd ho hi (absolute v hT)
  let J := energyReadings (d := d) v T
  have hread (j : EnergyIndex v T d) : Bound (fun x => ‖J x j‖) :=
    (show Bound (fun x => ‖J x‖) from energyReadings_controlled v T).mono
      fun x => norm_le_pi_norm (J x) j
  change Bound (fun x => ‖p.coefficient i a x‖)
  generalize hn : a.degree = n
  induction n using Nat.strong_induction_on generalizing a i with
  | ind n ih =>
    let K := p.coefficient i a
    let L (x : regular v.fixed) := x - atEnergy d v x
    let B := (antidiagonal a).erase (a,0)
    let B' := (antidiagonal a).erase (0,a)
    let F (b : (Fin r →₀ ℕ) × (Fin r →₀ ℕ)) (x : regular v.fixed) :=
      p.coefficient i b.1 (Letter.Period.Mark.Shift.piece (rescale s d) b.2 x)
    let H (j : EnergyIndex v T d) (b : (Fin r →₀ ℕ) × (Fin r →₀ ℕ)) (x : regular v.fixed) :=
      coeff b.1 (z.increment i j) * p.coefficient j b.2 x
    have hF (b) (hb : b ∈ B) : Bound (fun x => ‖F b x‖) := by
      obtain ⟨hne, hmem⟩ := mem_erase.mp hb
      have hab := mem_antidiagonal.mp hmem
      have hsecond : b.2 ≠ 0 := by
        intro hz
        exact hne (Prod.ext (by simpa only [hz, add_zero] using hab) hz)
      have hdeg := congrArg Finsupp.degree hab
      rw [map_add, hn] at hdeg
      have hpos := (Finsupp.degree_eq_zero_iff _).not.mpr hsecond
      exact Local.bound_comp (ih b.1.degree (by omega) i b.1 rfl) (Local.rescale_bound (d := d) s b.2)
    have hH (j) (b) (hb : b ∈ B') : Bound (fun x => ‖H j b x‖) := by
      obtain ⟨hne, hmem⟩ := mem_erase.mp hb
      have hab := mem_antidiagonal.mp hmem
      have hfirst : b.1 ≠ 0 := by
        intro hz
        exact hne (Prod.ext hz (by simpa only [hz, zero_add] using hab))
      have hdeg := congrArg Finsupp.degree hab
      rw [map_add, hn] at hdeg
      have hpos := (Finsupp.degree_eq_zero_iff _).not.mpr hfirst
      refine ((ih b.2.degree (by omega) j b.2 rfl).smul
        (norm_nonneg (coeff b.1 (z.increment i j)))).mono fun x => ?_
      change ‖coeff b.1 (z.increment i j) * p.coefficient j b.2 x‖ ≤ _
      rw [norm_mul]
    have hL : Bound (fun x => ‖K (L x)‖) := by
      have hnorm (x) : ‖K (L x)‖ ≤
          (∑ b ∈ B, ‖F b x‖) + ∑ j, ∑ b ∈ B', ‖H j b x‖ := by
        rw [show K (L x) = (∑ b ∈ B, F b x) - ∑ j, ∑ b ∈ B', H j b x
          from p.recurrence i a x]
        refine (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) ?_)
        exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => norm_sum_le _ _)
      exact ((Bound.sum hF).add (Bound.sum (I := univ) fun j _ => Bound.sum (hH j))).mono hnorm
    have hg : Bound (fun x => ‖K (L (G x))‖) :=
      Local.bound_comp hL (green_bound v hT hd ho hi h)
    have hfinite (j : EnergyIndex v T d) : Bound (fun x => ‖J x j * K (U j)‖) := by
      refine ((hread j).smul (norm_nonneg (K (U j)))).mono fun x => ?_
      rw [norm_mul, mul_comm]
    refine (hg.add (Bound.sum (I := univ) fun j _ => hfinite j)).mono fun x => ?_
    have hx : x = L (G x) + ∑ j, J x j • U j := by
      rw [show L (G x) = x - ∑ j, J x j • U j from h.inverse x, sub_add_cancel]
    conv_lhs => rw [hx]
    rw [map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))

end Rows
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end

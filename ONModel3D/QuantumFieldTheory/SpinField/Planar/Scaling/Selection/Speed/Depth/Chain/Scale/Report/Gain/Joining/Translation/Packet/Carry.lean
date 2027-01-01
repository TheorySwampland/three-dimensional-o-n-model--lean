module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Track

/-! Pass from the history sum to the retained charge, using exact empty-branch conservation beyond the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}


variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z : Tilt A} {t : ℂ} {B c v : ℝ} {R : Register Site} {x : Tower Z t H m n ℓ c}

variable {w : Payments} {F : Record}

theorem carry (hH : 0 ≤ H) (hr : R.parent j = Block.index 0 m)
    (hs : R.stops (j+1) = ∅)
    (hf : Branch m H (labels H U j) D (labels H U (j+1)) (R.current j)
      (F [] t) (weight (w j t) t) (fun V => F [V] t)) :
    retainedValue m hH (labels H U j) D (R.current j) (weight (w j t) t)
      (nextValue m H U ℓ j R w F t) ℓ j = readAt m H U ℓ j R D w F t := by
  by_cases hj : j ≤ ℓ/4
  · rw [kept hH hj,readAt,show ℓ/4+1-j = (ℓ/4+1-(j+1))+1 by omega,
      series,Finset.sum_apply]
    refine sum_congr rfl fun V _ => ?_
    rw [weight_prod,Pi.mul_apply,series_bill,nextValue,readAt,advance_eq hr hs,
      mul_comm (scale ..),mul_assoc]
  have hh := lt_of_not_ge hj
  rw [frozen hH hh,nextValue,readAt_after (Nat.lt_succ_of_lt hh),readAt_after hh]
  exact hf.empty

theorem Track.route (h : Track x B v w j R D F) (hn : ℓ/4 < n)
    (hr : ∀ i, R.parent i = Block.index 0 m) (hs : ∀ i, R.stops (i+1) = ∅) :
    Route x B v j R D (F [] t) (readAt m H x.sites ℓ j R D w F t) := by
  induction h with
  | done hf =>
    rw [readAt_after hn]
    exact .done hf
  | @step j R D F a K hj hk ha hw hK hf _ ih =>
    rw [← carry x.geometry.positive.le (hr j) (hs j) hf]
    exact .step hj hk ha hw hK hf (fun V hv hu => ih V hv hu hr hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end

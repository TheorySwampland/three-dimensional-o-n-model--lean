module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Tower

/-! Apply the same tower to all marked branches, changing only the current register, the active hole and the reading. -/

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

open Vacuum (pieces)
open Attach (Layers)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {U : Tilt A} {t : ℂ} {j n k L : ℕ} {B c a K v : ℝ}

inductive Route (x : Tower U t H m n k c) (B v : ℝ) :
    ℕ → Register Site → Finset (Finset Site) → Reading → ℂ → Prop
  | done {R : Register Site} {D : Finset (Finset Site)} {f : Reading}
      (hf : ∀ T ∈ packets H D, ‖f T‖ ≤ B/4 * ∏ X ∈ T, x.cost X) :
      Route x B v n R D f (f ∅)
  | step {j : ℕ} {R : Register Site} {D : Finset (Finset Site)} {f q : Reading}
      {w : Finset Site → ℂ} {b : Finset (Finset Site) → Reading} {a K : ℝ}
      (hj : j < n) (hk : 0 ≤ K) (ha : Precision.Count.constant H * exp (2-a) ≤ 1/2)
      (hw : ∀ X ∈ x.labels j, ‖w X‖ * exp (a*(X.card-1:ℕ)) ≤ K)
      (hK : allowance m H * K ≤ v*(1/4)^j)
      (hf : Branch m H (x.labels j) D (x.labels (j+1)) (R.current j) f w b)
      (more : ∀ V ∈ attached m H (x.labels j) (R.current j), V ∈ packets H D →
        Route x B v (j+1) (advance R j m V)
          (distant (lattice H) (x.labels (j+1)) (R.current j ∪ output m V)) (b V) (q V)) :
      Route x B v j R D f (retainedValue m x.geometry.positive.le (x.labels j) D
        (R.current j) w q k j)

variable {x : Tower U t H m n k c} {R : Register Site} {f : Reading} {y : ℂ}

theorem Route.layers (h : Route x B v j R D f y)
    (hb : 0 ≤ B) (hv : 0 ≤ v) (hr : ∀ i, R.parent i = Block.index 0 m)
    (hj : 1 ≤ j) (hd : D ⊆ x.labels j)
    (he : available (lattice H) (title m) (x.labels j) (R.current j) ⊆ D) :
    Layers k n (capacity H) B c v j R (value H (x.labels j) D (x.z j) f) y := by
  induction h with
  | done hf =>
    exact finish x.charge x.nonnegative hd x.small x.empty x.top hf
  | @step j R D f q w b a K ht hk ha hw hK hf _ ih =>
    refine layer hf (x.transfer j hj ht) x.geometry (x.includes hj ht)
      (x.connected j) (x.connected _) hd he ht le_rfl hb hv hk ha hw hK q ?_
    intro V hx hv
    exact ih V hx hv hr (Nat.le_succ_of_le hj) (filter_subset _ _)
      (update x.geometry (x.connected _) (hr j) V)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end

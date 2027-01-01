module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Cancel
import Mathlib.Tactic.Positivity

/-! Each inverse step spends a factor depending only on the fixed support budget and the block size. -/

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

variable {D' : Finset (Finset Site)} {a e h : ℕ} {f g : Leaf} {B b c : ℝ}

open Filter
local notation "base" => (width m : ℝ)
variable {N : ℕ} {x : Site}

variable {S' : Finset (Finset Site)} {y : Site}

variable {b b' : ℂ → Reading} {a i : ℕ} {E : ℝ}

theorem sum_error {ι : Type*} (s : Finset ι) {u v : ι → ℝ} {K : ℕ}
    (he : 0 ≤ E) (hk : s.card ≤ K) (h : ∀ x ∈ s, |u x - v x| ≤ E) :
    |∑ x ∈ s, u x - ∑ x ∈ s, v x| ≤ K * E := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) he

theorem Close.next (h : Close m H N j a D b b' E)
    (g : Geometry m H r u δ) (hj : j < N/2) (he : 0 ≤ E)
    (hu : contains (U j) (central m N j)) (hu' : contains (U' j) (central m N j))
    (hD : available (lattice H) (title m) (labels H U j) M ⊆ D)
    (hv : V ∈ active m H (labels H U j) D M a)
    (hs : inside (support V) (central m N j))
    (hb : RegularTable b 0) (hb' : RegularTable b' 0) (hk : a ≤ k) :
    Close m H N (j+1) (a-size V) (remainder m H U j M V)
      (pass m H (labels H U j) b V) (pass m H (labels H U' j) b' V)
      (multiplicity m k * E) := by
  intro T ht hy i hi
  rw [← pass_eq g hj hu hu' hy,pass_jet hb,pass_jet hb']
  refine sum_error _ he ?_ (fun c _ => h.shift g hj he hD hv hs ht hy hi c)
  rw [card_univ]
  exact count_choices g (mem_packets.mp ht).2 (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end

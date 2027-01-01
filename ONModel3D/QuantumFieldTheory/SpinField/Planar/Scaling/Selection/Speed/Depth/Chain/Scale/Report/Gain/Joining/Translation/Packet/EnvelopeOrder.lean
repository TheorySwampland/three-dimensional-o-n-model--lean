module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Weight
import Mathlib.Tactic.Positivity

/-! The disk gives a fixed coefficient cap independent of the size and shape of the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
variable {A : Type} [MeasurableSpace A]
    {T T' : Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

variable {x : Site} {a : A}

def cap (k : ℕ) (δ K : ℝ) := max 1 (K / min 1 (δ/2) ^ (k+1))

theorem row_bound (hd : T.Disk δ K) (hs : Smooth T 0) (x : Site) (a : A) (hi : i ≤ k) :
    ‖coeff (row T x a) i‖ ≤ cap k δ K := by
  rw [row_coeff hs,Complex.norm_real,Real.norm_eq_abs]
  have hR : 0 < min 1 (δ/2) := lt_min one_pos (half_pos hd.pos)
  have hm : min 1 (δ/2) < δ := (min_le_right ..).trans_lt (half_lt_self hd.pos)
  have h₁ : min 1 (δ/2) ≤ 1 := min_le_left ..
  refine le_trans ?_ (le_max_right ..)
  refine (jet_cap (hd.smooth x a) hR hm h₁ hd.price ?_ zero_le_one
    (i+1) (Nat.add_le_add_right hi 1)).trans_eq (mul_one _)
  intro z hz
  have hn : ‖z‖ = min 1 (δ/2) := by simpa [Metric.mem_sphere] using hz
  exact (hd.bound x a _ (sphere_subset_ball hm hz)).trans
    (mul_le_mul_of_nonneg_left (hn.trans_le h₁) hd.price)

theorem row_pair (hd : T.Disk δ K) (hd' : T'.Disk δ K) (hs : Smooth T 0) (hs' : Smooth T' 0)
    (he : 0 ≤ E) (hx : ∀ j ≤ k+1, |jet (T.u x a) j - jet (T'.u x a) j| ≤ E) :
    JetPair k E (cap k δ K) (row T x a) (row T' x a) := by
  have hc : 1 ≤ cap k δ K := le_max_left ..
  refine ⟨zero_le_one.trans hc,hs.row x a,hs'.row x a,fun i hi =>
    ⟨row_bound hd hs _ _ hi,row_bound hd' hs' _ _ hi,?_⟩⟩
  rw [row_coeff hs,row_coeff hs',← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (hx _ (by omega)).trans (le_mul_of_one_le_left he hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end

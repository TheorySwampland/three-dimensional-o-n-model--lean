module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Tables
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose both slopes and both volume prices before fixing any law.
The larger enlarged box covers the gradient and the transport tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open History (Stage)
open Carrier.Balance (Book)
open Carrier.Tier (Slim Respects)
open Joining.Projection (Certified Bounds forcing)
open Joining.Transport (rate target allowance)
open Real (log)
open scoped Classical Topology

structure Extent (m : ℕ) (a : Bounds) (B d c : ℝ) where
  D : ℝ
  W : ℝ
  T : ℝ
  Dpos : 0 < D
  Wlarge : 2*D+40 ≤ W
  Tpos : 0 < T
  short : 60*log B ≤ d*D
  long : 24*log B ≤ c*W
  rest : 32*log B ≤ Joining.Transport.exponent a 32/2*W
  card : ∀ i n : ℕ, n ≤ Joining.Transport.radius ((W+1)*width m + m) i →
    ((box n).card:ℝ)*B⁻¹^i ≤ T

variable {m : ℕ} {a : Bounds} {B d c : ℝ}

theorem extent (m : ℕ) (a : Bounds) (hB : 1 < B) (hd : 0 < d) (hc : 0 < c) :
    Nonempty (Extent m a B d c) := by
  have hl := Real.log_pos hB
  have hp := half_pos (Joining.Transport.exponent_pos a (by decide : 0 < 32))
  let D := 60*log B/d
  let W := max (2*D+40) (max (24*log B/c) (32*log B/(Joining.Transport.exponent a 32/2)))
  have hD : 0 < D := by unfold D; positivity
  have hw : 2*D+40 ≤ W := le_max_left ..
  have hW : 0 ≤ W := by linarith only [hD,hw]
  obtain ⟨T,hT,ht⟩ := Precision.linear_box_card hB
    (show 0 ≤ (W+1)*width m + m by positivity)
  refine ⟨D,W,T,hD,hw,hT,?_,?_,?_,ht⟩
  · exact (div_le_iff₀' hd).mp (le_refl D)
  · exact (div_le_iff₀' hc).mp (le_max_of_le_right (le_max_left ..))
  · exact (div_le_iff₀' hp).mp (le_max_of_le_right (le_max_right ..))

namespace Extent

variable (u : Extent m a B d c)

theorem Wnn : 0 ≤ u.W := by linarith only [u.Wlarge,u.Dpos]

theorem DW : u.D ≤ u.W := by linarith only [u.Wlarge,u.Dpos]

theorem enlarged : u.W ≤ (u.W+1)*width m + m := by
  have hm : (1:ℝ) ≤ width m := by exact_mod_cast (show 1 ≤ width m by unfold width; omega)
  have hw := u.Wnn
  exact (le_add_of_nonneg_right zero_le_one).trans
    ((le_mul_of_one_le_right (by positivity) hm).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))

theorem extend {i n : ℕ} {L : ℝ} (hl : L ≤ u.W) (hn : n ≤ Joining.Transport.radius L i) :
    n ≤ Joining.Transport.radius ((u.W+1)*width m + m) i :=
  hn.trans (Nat.ceil_mono (mul_le_mul_of_nonneg_right (hl.trans u.enlarged) (by positivity)))

theorem outer (i : ℕ) : ((box (Joining.Transport.radius u.W i)).card:ℝ)*B⁻¹^i ≤ u.T :=
  u.card i _ (u.extend le_rfl le_rfl)

end Extent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end

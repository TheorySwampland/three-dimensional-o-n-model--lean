module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Finite
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Finite

/-! The finite free law is dominated by the lattice law on the
actual support of each magnetic reading. The true record and the old
white panel are both kept in the initial information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics Scale Shell
open NonGaussian (boxSum)
open NonGaussian.Threshold (boxSum_pos boxSum_mono)

variable {ν : State} {n B : ℕ} {M δ m N : ℝ} {d : Rate} (g : Problem n M δ m B)
    (t : Grid ν g.R N) (G : Gap g.y g.R ∅) (k : ℕ) (u : Fin n → ℝ)

theorem finiteEstimate_of_quarter (hb : 0 < B) (hw : 1/G.width ≤ N^t.β) (hn : 343 ≤ N)
    (hκ : 4*d.α ≤ tolerance t.α)
    (hroom : 4 * panelConstant t.α t.C t.J * magneticConstant t.α t.C t.J ≤ N^(epsilon t.α/4))
    (h : t.finiteTail g G k u d.C d.α →
      t.Quarter (t.U G g.J) (t.W G g.J) g.μ (boxSum ν B) g.W G.P (g.seen k u) d) :
    t.finiteEstimate g G k u d.C d.α := by
  intro he
  have ha : ball g.y g.R G.b ⊆ g.W :=
    (ball_mono G.two).trans ((subset_neighborhood _).trans (g.interior hb))
  have hp : G.P ⊆ g.W := G.inside.trans ((ball_mono G.lt.le).trans ha)
  have hv : t.W G g.J ⊆ g.W :=
    Geometry.region_middle.trans (G.middle_band.trans (sdiff_subset.trans ha))
  have hν := t.resolution.growth.free
  exact t.paid_average G (boxSum_pos hν B) (boxSum_mono hν g.unit_le)
    (g.resamples hb) hp hv (g.seen_local k u) (Pulse.domination hν g.σ (hv.trans g.contains))
    hw hn hκ hroom (h he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Measured.Rate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Project only the first odd band at the end of the scalar
comparison. All discarded odd levels receive their physical
decay before the odd normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Calibration.High (Supply)
open Network.Eliminate (low)
open Network.Flow.Slot (Mass dimension)
open QFTInfra.Foundation (Point)
open Tower
open Channel
open Coordinate

namespace Measured

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u θ : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)
    (s : Spectrum Q Δ) (hp : 0 ≤ p)

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
variable {G V W : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : Projection.Section (Mass X.F u) V)
    (o : Projection.Section (Mass X.F u) W)
    {n m : ℕ} {c R K C : ℝ} {v : Table.Map X.F.Tone}

variable [FiniteDimensional ℝ (low Q Δ Δ)]

def Odd (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (θ R K c C : ℝ) (n : ℕ) (v : Table.Map X.F.Tone) : Prop :=
  ∀ (z : Point 2) (D : Carrier.State E G →L[ℝ] Carrier.State E G), Law X G n v K z D →
  ∀ (i : Carrier.Entry G a.push (First.graphInsert s hp X a) R)
    (j : Carrier.Entry G a.pull (a.push.comp (First.graphInsert s hp X a)) R),
    Carrier.Aligned (readOdd X s hp a) (repOdd X s hp a) (moveOdd X a n v z)
      (factor X n v • Carrier.pass i j D) z ((B^n)^(-(3+4*θ))) c C

theorem oddAt {L : First.odd s hp ≃L[ℝ] First.odd s hp}
    (hf : a.Fits (First.off s hp) X.m.Q)
    (w : Band.Sector X a (First.off s hp) n v L c C) (hd : 3 < d)
    (hΔ : Δ ≤ p) (hg : Supply.Gap θ Q Δ d) (hγ : Δ + 4*θ ≤ d)
    (ht : factor X n v * (B^n)^(3-Δ) ≤ 2) :
    Odd X s hp a G θ R K c (Carrier.oddPrice G a (First.off s hp) X.m.Q X.m.S K R) n v := by
  intro z D h i j
  have he := First.scale s hp X a w
  obtain ⟨Z,hZ,_⟩ := First.back s hp X he
  obtain ⟨hi,ho⟩ := Section.orthogonal_norm (First.first s hp)
  have hb : 1 ≤ B^n := one_le_pow₀ X.large.le
  have hm := Carrier.odd i j (First.small s hp) h
    (Real.rpow_nonneg (pow_pos X.F.ratio.property _).le _) hf X.m.project_S
    (lift X a _ w) (inverse X a _ w hd) (w.shape z) (w.exact_on z)
    (c := c) (z := z) (w.near z) hi ho (Z := Z) hZ hb (Channel.positive X n v) ht
    (Real.rpow_le_rpow_of_exponent_le hb (neg_le_neg hγ))
    (First.front s hp X hΔ hg he)
  rw [show 3+(Δ+4*θ)-Δ = 3+4*θ by ring] at hm
  exact hm

end Measured

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

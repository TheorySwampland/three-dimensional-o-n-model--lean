module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Bound

/-! # Motion of the physical white panels

The support is fixed before sampling. Each segment has nonnegative
slope, vanishes off its designated annulus, and contributes at least
one native unit on the middle third. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal


open StatisticalMechanics.PhaseDiagram
open Critical.Interaction hiding radius
open Scaling.Equator.Window

namespace Band

variable {I : Type} {N : Nets} {ν : Grid.Law} {r L n : ℕ} {ω : Nets.Sample} {b e : Bool}
    {c v z : Site} {j : I → Nets.Label} {A : Finset I} {i : Fin n}

theorem derivative_zero (h : Space N b L n) (ν : Grid.Law) (ω : Nets.Sample)
    (j : I → Nets.Label) (A : Finset I) (X : ℝ) (w : Point 2)
    (hz : ¬main (center c L v) (width L) e i z) :
    derivative N ν ω b j A X w (groups N ω b c L v w e) z i = 0 := by
  unfold derivative
  rw [Finset.sum_eq_zero,mul_zero]
  intro u hu
  unfold pulseRate
  split
  · rename_i hcol
    have eq := (mem_owners.mp hu).2
    rw [hcol] at eq
    rw [← eq,groups_fixed h ω w hz,zero_div]
  rfl

theorem derivative_lower (hν : IsFreeBoundaryState betaChi ν)
    (p : Panel N r ω b j A c L v) (h : Space N b L n)
    {X : ℝ} (hX : 0 ≤ X) (w : Point 2)
    (hz : mid (center c L v) (width L) e i z) :
    z ∈ support N r ω j (rows N ω c L v j A e) ∧
    unitDose N ν b X / maxWeight ≤ derivative N ν ω b j (rows N ω c L v j A e) X w
      (groups N ω b c L v w e) z i := by
  obtain ⟨u,hu,he⟩ := rows_cover p h hz
  have hi : u ∈ owners N ω j (rows N ω c L v j A e) z :=
    mem_owners.mpr ⟨hu,by rw [he]⟩
  refine ⟨mem_support.mpr ⟨p.in_box (mid_ball hz),u,hi⟩,?_⟩
  have hb := native_pos hν N b
  refine (div_le_self (div_nonneg hX hb.le) maxWeight_ge).trans ?_
  unfold derivative
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (Finset.single_le_sum
    (f := fun q => pulseRate N ν b w (groups N ω b c L v w e i) (j q))
    (fun _ _ => rate_nonneg hν _ _ _ _ _) hi)) hX
  rw [he,pulseRate,ite_eq_left rfl]
  exact div_le_div_of_nonneg_right (groups_lower N ω b w hz) hb.le

def table (N : Nets) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample) (b : Bool)
    (j : I → Nets.Label) (A : Finset I) (c : Site) (L : ℕ) (v : Site) (X : ℝ)
    (w : Point 2) (a : Coefficient) (e : Bool) (u : Fin n → ℝ) : Ramp.Panel :=
  whitePanel N ν r ω b j (rows N ω c L v j A e) X
    (profile N w (shifted (groups N ω b c L v w e) a u))

theorem motion (hν : IsFreeBoundaryState betaChi ν) (p : Panel N r ω b j A c L v)
    (h : Space N b L n) {X : ℝ} (hX : 0 ≤ X) (w : Point 2)
    {a : Coefficient} (ha : baseRange a) (e : Bool) :
    Ramp.Shell.Motion maxWeight (unitDose N ν b X) (center c L v) (unit e * width L)
      (@start n) (@stop n) (support N r ω j (rows N ω c L v j A e))
      (derivative N ν ω b j (rows N ω c L v j A e) X w (groups N ω b c L v w e))
      (table N ν r ω b j A c L v X w a e) := by
  refine ⟨fun _ _ => rfl,?_,?_,?_,?_,?_⟩
  · intro u hu z _
    have hj : Set.InjOn j (rows N ω c L v j A e : Set I) :=
      p.distinct.mono (fun _ hx => rows_subset hx)
    exact weight_bounds hν p.comparable hj r ω b w
      (shifted_bounded (groups_pairwise h ω c v w e) ha hu) hX z
  · exact fun z _ i => derivative_nonneg hν N ω b j _ hX w _ z i
  · exact fun _ _ _ hz => derivative_zero h ν ω j _ _ w hz
  · exact fun _ _ hz => derivative_lower hν p h hX w hz
  · exact fun u _ i t _ z _ => weight_update N ν r ω b j _ X w _ a u i t z

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Weak
import Mathlib.Tactic.Abel

/-! Finite truncations of the corrected contact band approach the touch reading after subtracting one drift per point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical

open Network.Flow.Room (Cut Proper Inside Enclosure LocalAt socket)
open Network.Flow.Mark.Tree (nodes mem_nodes)
variable {κ T : Type} {F : Network.Flow.Frame κ} {N : Tuning κ} {q g : Sphere}
    {w v : Family} {n : ℕ} {a : Fin w.1} {y : Point 2}

open Flow.Joint.Density (Sums)
open Flow.Joint.Density.Annulus (Total total)
open Weak (Approach carve peel)
open MeasureTheory Filter
open scoped Topology
variable {J : Type} [CommRing J] [Algebra ℝ J] {f : Point 2 → J}
    {m z δ d c : J} {B : ℝ}
local notation "R" => F.pit N g
local notation "U" => Weak.region (Prod.fst g) R
local notation "T₀" => peel (Prod.fst g) R B

theorem contact_limit
    (ht : ∀ i, Total (T₀ i) f (total (T₀ i) f))
    (hb : 1 < B)
    (hs : Sums (fun i => total (T₀ i) f - m*z) (c + δ*z)) :
    Approach Set.univ
      (fun l y => (U).indicator (carve f g.1 R B l) y -
        unitTest F N g y • ((l • m + δ + d) * z)) (c-d*z) := by
  have hp : 0 < R := (resize (F.finer _) g).2.property
  let v i := total (T₀ i) f
  let w l := (∑ i ∈ range l, v i) - (l • m + δ + d) * z
  have hu (l : ℕ) := Weak.indicator (Weak.carve_total hp hb v ht l)
    (Weak.region_measurable ..)
  refine (Weak.approach_iff (v := w) (Eventually.of_forall fun l =>
    Weak.sub (hu l) (unit_total F N g _))).mpr fun μ => ?_
  have he (l : ℕ) :
      μ (w l) = (∑ i ∈ range l, μ (v i - m*z)) - μ ((δ+d)*z) := by
    rw [← map_sum,← map_sub,sum_sub_distrib,sum_const,card_range]
    unfold w
    rw [add_assoc _ δ d,add_mul,smul_mul_assoc,sub_add_eq_sub_sub]
  simp_rw [he]
  have hh : μ (c-d*z) = μ (c+δ*z) - μ ((δ+d)*z) := by
    rw [← map_sub,add_mul,add_comm (δ*z),add_sub_add_right_eq_sub]
  rw [hh]
  exact (hs μ).tendsto_sum_nat.sub_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Row

/-! View the linear part as a family supported exactly on singletons.
The estimate is stated in the form consumed by the activity recurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow Acceleration
open Slot (Mass Room)
open Letter.Period.Magnetic.Report (zone)
open Cluster (Scheme)
open Precision.Activity (size)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gap.Broad (Buffer Solution)
open Meet.Terminal (rule)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J q R Z : ℝ}
    {η : Wide} {m n : ℕ} (g : Scheme F u r H δ m n) (l : Length F u r δ)
    {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} (y : Solution b h o U hc J C)
    (p : Law A) (d : Entries A F (r*(1/2+δ)) r) (z : Site) (pad : A) (x : Bundle.Pair F u r)

def linear (q : ℝ) : Entries A F (r*(1/2+δ)) r := fun Y =>
  if hY : Y.card = 1 then
    cast (congrArg (fun X => Precision.Activity A (Support.Space F (r*(1/2+δ)) r X) X)
      (card_eq_one.mp hY).choose_spec.symm)
      (Precision.Activity.single (card_eq_one.mp hY).choose
        (row g l y p d (card_eq_one.mp hY).choose pad x q))
  else 0

theorem linear_zero {Y : Finset Site} (hY : Y.card ≠ 1) :
    linear g l y p d pad x q Y = 0 := dite_eq_right hY

theorem linear_single :
    linear g l y p d pad x q {z} = Precision.Activity.single z (row g l y p d z pad x q) := by
  rw [linear,dite_eq_left (card_singleton z)]
  have hh (a : Site) (ha : ({z} : Finset Site) = {a}) :
      cast (congrArg (fun X => Precision.Activity A (Support.Space F (r*(1/2+δ)) r X) X) ha.symm)
        (Precision.Activity.single a (row g l y p d a pad x q)) =
        Precision.Activity.single z (row g l y p d z pad x q) := by
    have hz : z = a := singleton_injective ha
    subst a
    rfl
  exact hh _ (card_eq_one.mp (card_singleton z)).choose_spec

set_option maxHeartbeats 900000 in
theorem linear_sum :
    ∑ a, linear g l y p d pad x q {z} a = ∑ i, part g η z i q x := by
  rw [linear_single]
  refine Eq.trans ?_ (row_sum g l y p d z pad x)
  exact Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun _ => rfl

set_option maxHeartbeats 900000 in
theorem linear_bound {D : Finset (Finset Site)} {A₀ L : ℝ}
    (ho : Precision.Fast.On q D d L) (ht : 0 ≤ L)
    (hz : ∀ a, {a} ∉ D → d {a} = 0) (hq : 1 ≤ q) (hx : ‖x‖ ≤ Z)
    (he : ∀ X ∈ D, Bundle.extend F r g.room X (∑ j, d X j) = Bundle.view F u r A₀ X x.1)
    (hy : C = fraction l η * R) {Y : Finset Site} (hY : Y.card = 1) :
    size (linear g l y p d pad x q Y) ≤ R/4*L + fee F η r (zone m t) U n * Z := by
  obtain ⟨a,rfl⟩ := card_eq_one.mp hY
  rw [linear_single]
  refine le_trans ?_ (row_bound g l y p d a pad x ho ht hz hq hx he hy)
  exact le_of_eq (Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end

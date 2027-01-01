module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Scattered

/-! For a singleton support, separate the retained packet and the one
possible vacancy before taking the signed difference of channel laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Space)
open Acceleration.Cluster (Scheme child child_output child_mem child_injective)
open Register (Packet)
open Turn
open Draw (Marked Mark choices)
open Letter.Period.Magnetic.Packing (Grid)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Slot (Mass Room)
open Precision.Raise (Record child_free child_cover laws applyRows)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ : ℝ} {n m : ℕ}
    {Y M : Finset Site} {D S : Finset (Finset Site)} {z : Site} {i : Grid m}
    (g : Scheme F u r H δ m n) (l : Length F u r δ) (η : Wide)
    (J : Finset (Grid m)) (pad : A) (P L : Site → Word A m → Law A)
    (d : Entries A F (r*(1/2+δ)) r) (U : A → Mass F u)

local notation "v" => r*(1/2+δ)

open Precision.Circuit (Vacancy scattered scattered_at pieces missing kept)
variable {w : Mark D} (hc : Draw.Cluster m H w) (hY : Register.output m D = Y)

theorem two_pieces {E : Type} [AddCommMonoid E] (f : Finset (Finset Site) → E)
    (hd : D.card = 1) :
    ∑ B ∈ D.powerset, f B = f D + f ∅ := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp hd
  rw [show ({x} : Finset (Finset Site)) = insert x ∅ from rfl,
    sum_powerset_insert (notMem_empty _),powerset_empty,sum_singleton,sum_singleton,add_comm]

theorem retained (M : Finset Site) (he : Register.output m D = Draw.output m w) :
    pieces g η J pad P L l.edge l.small l.lattice d U hc M D =
      form g l η J pad P L d U hc.1 he.subset ∅ := by
  have hm : missing m w D = ∅ := by
    rw [← card_eq_zero,(kept m M w).card,sdiff_self]
    rfl
  rw [pieces,dite_eq_left (kept m M w),Precision.Circuit.row,hm]
  rfl

theorem none_output (m : ℕ) (Y : Finset Site) : Register.output m ∅ ⊆ Y := by
  simp [Register.output]

theorem detached (M : Finset Site) (he : Register.output m D = Draw.output m w) :
    pieces g η J pad P L l.edge l.small l.lattice d U hc M ∅ =
      if Vacancy m M w ∅ then
        form g l η J pad P L d U (Free.packet H) (none_output m _) univ
      else 0 := by
  have hm : missing m w ∅ = univ := by
    rw [missing,sdiff_empty,he,Precision.Raise.marked]
    ext a
    simp
  by_cases hv : Vacancy m M w ∅
  · rw [pieces,dite_eq_left hv,ite_eq_left hv,Precision.Circuit.row,hm]
    rfl
  rw [pieces,dite_eq_right hv,ite_eq_right hv]

include hc in
theorem scatter_split (M : Finset Site) (hd : D.card = 1) (ho : Draw.output m w = Y) :
    scattered g η J pad P L l.edge l.small l.lattice d U M Y ⟨D,w⟩ =
      form g l η J pad P L d U hc.1 hY.subset ∅ +
      (if Vacancy m M w ∅ then
        form g l η J pad P L d U (Free.packet H) (none_output m Y) univ
      else 0) := by
  cases ho
  rw [scattered_at g η J pad P L l.edge l.small l.lattice d U M hc,Precision.Circuit.scatter,
    two_pieces _ hd,retained g l η J pad P L d U hc M hY,detached g l η J pad P L d U hc M hY]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone
end

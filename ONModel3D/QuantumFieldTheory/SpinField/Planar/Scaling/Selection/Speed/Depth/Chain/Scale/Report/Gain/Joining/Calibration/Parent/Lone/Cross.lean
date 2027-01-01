module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone.Scatter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone.Index

/-! The difference between a singleton draw and its quadratic charge restores
the old law at this child and the vacant correction precisely at the center. -/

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

open Precision.Circuit (Vacancy scattered)
variable {w : Mark D} (hc : Draw.Cluster m H w) (hY : Register.output m D = Y)
    (M : Finset Site) (x : Bundle.Pair F u r) (q : ℝ)
    (p : ∀ Y : Finset Site, Law (↥Y → A))

theorem cross_cast (hD : Register.Cluster m H D) :
    cast (congrArg (fun Z => Precision.Activity A (Space F (v) r Z) Z) hY)
      (Precision.Raise.cross g η J pad P L l.edge l.small l.lattice d U hD) =
    form g l η J pad P L d U hD.1 hY.subset univ := by
  subst Y
  rfl

include hc in
theorem cross (hs : Register.size D = 1) (ho : Draw.output m w = Y) :
    Precision.Circuit.value g η J pad P L l.edge l.small l.lattice d U M x p q Y ⟨D,w⟩ =
    form g l η J pad P L d U hc.1 hY.subset univ := by
  rw [Precision.Circuit.value,dite_eq_left (And.intro hc ho),dite_eq_left hs,Precision.Circuit.original_change]
  exact cross_cast g l η J pad P L d U hY (Precision.Circuit.original_cluster hc hs)

theorem split (hz : z ∈ M) (i : Grid m) (w : Mark (child z i))
    (c : ↥({z} : Finset Site) → A) :
    scattered g η J pad P L l.edge l.small l.lattice d U M {z} ⟨_,w⟩ c -
      Precision.Circuit.value g η J pad P L l.edge l.small l.lattice d U M x p q {z} ⟨_,w⟩ c =
    applied g l η z i d U pad (L z) (child_free J {z} (child z i)) (child_cover J _ _)
      (c ⟨z,mem_singleton_self _⟩) +
      (if i = center m then
        form g l η J pad P L d U (Free.packet H) (none_output m {z}) univ c
      else 0) := by
  have hy := child_output z i
  have hs := (Register.mem_fiber.mp (child_mem g z i)).2.2
  have hc : Draw.Cluster m H w := by
    refine ⟨(packet g z i).1,?_⟩
    rw [Draw.lone (packet g z i).1 hs]
    exact (packet g z i).2
  have ho := (Draw.lone (m := m) (packet g z i).1 hs w).trans hy
  rw [scatter_split g l η J pad P L d U hc hy M (card_singleton _) ho,
    cross g l η J pad P L d U hc hy M x q p hs ho,
    Pi.add_apply,add_sub_right_comm,original g l η J pad P L d U z i c,
    vacant hz w]
  split <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone
end

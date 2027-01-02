module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Occupation.Address

/-! At order m the generator uses an old-graph term and one atomic address increment. Its action increases degree in the set of permitted addresses by at most one, irrespective of m. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {δ : ℝ}
    {U A : Finset Site} {D : Program F u r η θ B}
    {f : Table.Map (Fiber F u r V)}

open Scaling.Equator.Quiet.Level.Refined.Valuation (alternating alternating_insert alternating_congr)
variable {d n : ℕ} {P Q : Sheet F u r}

theorem Degree.act (h : Degree d P) (hab : Screened D) (ha : η.val ≤ a.val)
    (m : ℕ) (hs : ∀ V, Stack.Symmetric a (P V))
    (hq : ∀ V w, Q V w = Collar.act D a m V w (P V)) : Degree (d+1) Q := by
  intro X A hx hA w
  have he (S : Finset Site) (hS : S ⊆ A) :
      slice Q X S w =
        Collar.act D a m X w (slice P X S) + ∑ i ∈ S, Collar.increment D a m P w i S := by
    rw [slice,within_at,hq]
    exact hab.expand ha m P S (Disjoint.mono_right hS hx) (hs _) w
  rw [alternating_congr he,alt_add,h.linear hx (by omega) _,zero_add,alt_available]
  exact sum_eq_zero fun _ hi => h.increment m w hx hA hi

def shift (Y : Finset Site) (P : Sheet F u r) : Sheet F u r :=
  fun X => within subset_union_left (P (X ∪ Y))

theorem Degree.shift (h : Degree d P) (Y : Finset Site) : Degree d (Collar.shift Y P) := by
  intro X A hx ha w
  by_cases hy : Disjoint Y A
  · have he (S : Finset Site) :
        slice (Collar.shift Y P) X S w = slice P (X ∪ Y) S (enlarge subset_union_left w) := by
      rw [slice,Collar.shift,within_trans,slice]
      refine Eq.trans ?_ (within_at subset_union_left _ w)
      rw [within_trans]
      have he := within_congr (show X ⊆ (X ∪ S) ∪ Y from
        subset_union_left.trans subset_union_left)
        (show X ⊆ (X ∪ Y) ∪ S from subset_union_left.trans subset_union_left)
        P (by rw [union_assoc,union_assoc,union_comm S Y])
      exact congrArg (Table.eval w) he
    simp only [he]
    exact h _ _ (disjoint_union_left.mpr ⟨hx,hy⟩) ha _
  obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hy
  rw [← insert_erase hi',alternating_insert _ (notMem_erase _ _)]
  refine sum_eq_zero fun S _ => ?_
  have he : (X ∪ insert i S) ∪ Y = (X ∪ S) ∪ Y := by
    ext j
    by_cases hj : j = i
    · simp [hj,hi]
    simp [hj]
  have hz : slice (Collar.shift Y P) X (insert i S) = slice (Collar.shift Y P) X S := by
    rw [slice,slice,Collar.shift,Collar.shift,within_trans,within_trans]
    exact within_congr _ _ _ he
  simp only [hz,sub_self,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end

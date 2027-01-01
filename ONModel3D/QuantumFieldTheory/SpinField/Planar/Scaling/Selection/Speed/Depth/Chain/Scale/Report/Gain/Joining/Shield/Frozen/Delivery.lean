module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Switch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Direct.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Separation

/-! Only configurations reached by the actual branches require a measurement. The incoming and outgoing partial histories are both of this form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen

open Finset Network Network.Flow Acceleration
open Support (Space Fiber)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ}
    {X Z : Finset Site} {D V T : Finset (Finset Site)}

open Fair (SlotIndex append Valid)
variable {j k : ℕ} {L : Finset SlotIndex}

open Slot (Mass)
open Turn.Draw (Marked Mark choices mem_choices Choice assemble)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Packet)
variable {q H δ : ℝ} {m a : ℕ} {S : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (P : Mass F u →L[ℝ] Mass F u)
    {x : ℕ → Bundle.Activity F u r} {J : Finset SlotIndex → View F u r → ℝ}

open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (packets mem_packets labels outside outside_subset Reading)
open Translation.Reversal.Average (branches)
open Direct (Delivered Route parent Moves Exact)
variable {U : ℕ → Finset Site} {M₀ M : Finset Site} {v : Marked} {N : ℕ}

def registered (q : ℝ) (x : ℕ → Bundle.Activity F u r)
    (J : Finset SlotIndex → View F u r → ℝ) (L : Finset SlotIndex) : ℂ :=
  J L (rowAt q x)

def Measured (F : Frame κ) (u r : ℝ) (m : ℕ) (H : ℝ) (U : ℕ → Finset Site)
    (M₀ : Finset Site) (N : ℕ) (J : Finset SlotIndex → View F u r → ℝ) :=
  ∀ j ≤ N, ∀ L, Delivered m H U j M₀ L → Indexed L (J L)

def Compatible (U : ℕ → Finset Site) (M₀ : Finset Site) (N : ℕ)
    (J : Finset SlotIndex → View F u r → ℝ) :=
  ∀ j < N, ∀ M L, Route m H U M₀ j M L →
    ∀ v ∈ branches m H (labels H U (j+1)) (M.image (index 0 m)),
      v.1 ⊆ outside H (U (j+1)) M →
        ∀ T ∈ packets H (outside H (U (j+2)) (parent m M v)),
          OnWords g η P J L j v.1 T (labels H U (j+1))

theorem move (hP : Stable P) (hj : j < N)
    (hl : ∀ X ∈ labels H U (j+2), line q (x (j+1)) X =
      ∑ i : ↥(choices m H (labels H U (j+1)) X),
        Turn.Draw.selected g η q (Bundle.duplicate F u r P (x j)) i)
    (hf : Measured F u r m H U M₀ N J) (he : Compatible g η P U M₀ N J)
    (hr : Route m H U M₀ j M L)
    (hv : v ∈ branches m H (labels H U (j+1)) (M.image (index 0 m)))
    (ha : v.1 ⊆ outside H (U (j+1)) M) :
    Moves m H U (registered q x J) j L v M := by
  intro T hT
  have ht := (mem_packets.mp hT).1
  have h₁ : Fresh L (j+1) := fun i hi => (Nat.lt_succ_of_le (hr.valid i hi).1).ne
  have h₂ : Fresh L (j+2) := fun i hi =>
    (Nat.lt_succ_of_le (Nat.le_succ_of_le (hr.valid i hi).1)).ne
  refine switch g η P (x := x) (q := q) (V := v.1) (T := T)
    (S := labels H U (j+1)) (J := J) hP h₁ h₂ (fun X hX => hl X (outside_subset _ _ _ (ht hX)))
    (mem_packets.mp hT).2 ?_ ?_ ?_ (he _ hj M L hr v hv ha T hT)
  · exact Translation.Reversal.Average.disjoint (P := labels H U (j+2))
      (M := M.image (index 0 m)) (v₀ := v) g.geometry
      (mem_packets.mp (Fair.branch_packet hv)).2 ht
  · exact hf (j+1) hj _ ⟨_,_,hr.step hv ha,T,hT,rfl⟩
  intro c
  exact hf j hj.le _ ⟨_,_,hr,_,Direct.allowed g.geometry hv ha hT c,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end

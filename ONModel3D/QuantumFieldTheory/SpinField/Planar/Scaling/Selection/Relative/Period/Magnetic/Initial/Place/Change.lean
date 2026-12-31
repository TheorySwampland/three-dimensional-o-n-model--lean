module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Extend

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Detector

/-! The scalar reading of the replacement in the enlarged cell
equals the reading in the original cell. First fix every other
diagram, and then integrate each remaining coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Place

open Network Network.Flow Finset
open Mark.Book (Remote)
open Slot (Local Room Mass point pairing readAt)
open Initial.Window (shrink)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {n : ℕ}
    {S T : Placement.Layout F u u n} {i : Fin n} {d : ℕ}
    (h : Room F u η γ) (o : F.Tables) (m : ℕ) (O : Family)

local notation "W" => Mass F u
local notation "x₀" => F.slice o η.width

def reading (S : Placement.Layout F u u n) (Y : Fin n → W) :=
  pairing h.fit.one h.upper η O o x₀ (shrink h m (S.product η h.fit.one h.upper Y))

theorem separate (S : Placement.Layout F u u n) : Separate (reading h o m O S) :=
  Window.shrink_product h m S (readAt h.fit.one h.upper η O o x₀)

theorem atom (S : Placement.Layout F u u n) (x : Fin n → Local F u) (i : Fin n) (w : Local F u) :
    reading h o m O S (Function.update (fun j => point η (x j)) i (point η w)) =
      value F.cost F.period_pos o η.width
        (join O (Slot.shrinkBy (Slot.scale F m) (S.assemble (Function.update x i w)).val)) := by
  have he : Function.update (fun j => point η (x j)) i (point η w) =
      fun j => point η (Function.update x i w j) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [he,reading,S.product_point,Window.shrink_point,Slot.pairing_point,F.put_slice]
  rfl

variable {O} (hO : Remote F O) (hi : Invariant F (value F.cost F.period_pos o η.width))
    (hc : Open S i) (x : Fin n → Local F u)
local notation "X" => (fun j => point η (x j))

include hO hi hc

theorem larger (M : W) :
    reading h o m O S (Function.update X i M) =
      pairing h.fit.one h.upper η (socket S x i m O) o x₀ M := by
  have hp : Tested (pairing h.fit.one h.upper η (socket S x i m O) o x₀) :=
    ⟨_,fun _ => rfl⟩
  refine congrFun ((separate h o m O S X i).ext_point η hp ?_) M
  intro w
  rw [atom,Slot.pairing_point,F.put_slice]
  exact (hi _ _ _ (socket_valid h hO S x i m hc w)
    (global_valid h hO m _) (socket_nodes S x i m w)).symm

theorem smaller (ha : Align S T i d) (M : W) :
    reading h o m O T (Function.update X i M) =
      pairing h.fit.one h.upper η (socket S x i m O) o x₀ (shrink h d M) := by
  have hp := Window.shrink_tested h d (readAt h.fit.one h.upper η (socket S x i m O) o x₀)
  refine congrFun ((separate h o m O T X i).ext_point η hp ?_) M
  intro w
  change reading h o m O T (Function.update X i (point η w)) =
    pairing h.fit.one h.upper η (socket S x i m O) o x₀ (shrink h d (point η w))
  rw [atom,Window.shrink_point,Slot.pairing_point,F.put_slice]
  exact (hi _ _ _ (socket_valid h hO S x i m hc (Window.reduced h d w))
    (global_valid h hO m _) (ha.align_nodes x m O w)).symm

variable {Δ σ : ℝ} {R : Report.Replacement F u Δ σ}

def Substitute (h : Room F u η γ) (o : F.Tables) (R : Report.Replacement F u Δ σ) : Prop :=
  ∀ O : Family, Remote F O → ∀ Z : Fin 2 → Mass F u, Mark.Orbit.project Z = Z →
    ∀ c n, pairing h.fit.one h.upper η O o (F.slice o η.width) (shrink h n (Z c)) =
      pairing h.fit.one h.upper η O o (F.slice o η.width) (projected R Z c n)

theorem change (ha : Align S T i d) (hr : Substitute h o R)
    (Y : Fin n → W) (Z : Fin 2 → W) (hz : Mark.Orbit.project Z = Z) (c : Fin 2) :
    reading h o m O S (Function.update Y i (projected R Z c d)) =
      reading h o m O T (Function.update Y i (Z c)) := by
  refine mixed η i _ _ (separate h o m O S) (separate h o m O T) (fun x => ?_) Y
  rw [larger h o m hO hi hc x,smaller h o m hO hi hc x ha]
  exact (hr _ (socket_remote hc h x m hO) Z hz c d).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Place
end

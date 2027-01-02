module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Exterior

/-! Compute the root against a remote word or any linear combination of such words. A single cutoff works throughout the observation region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Network Network.Flow
open Network.Flow.Mark (Book Space word Leg)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Insertion
open Letter.Period.Magnetic.Insertion.Tree.Route (hit)
open Letter.Period.Magnetic.Insertion.Chain (up down any_cut)
open Letter.Period.Magnetic.Insertion.Tree.Route.Remote (count_left count_right count_drop)
open Network.Flow.Room (Cut Proper)
open Finset Filter
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    (b : Book κ) (L : Space J →ₗ[J] J) (K : Point 2 → Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (C : ℕ → Point 2 → Matrix κ κ J)
    {F : Network.Flow.Frame κ} (N : Tuning κ) (z : Spherical.Atlas.Space)
    {w : Family} {n : ℕ} {a : Fin w.1} {g : Sphere}
    (hf : Fit F) (he : F.ends = b.ends) (hp : Slot.Placement F (1/3))
    (c : ℕ → J)

local notation "t₀" => Clip.width F N
local notation "k₀" => (fun j y => sensor z (t₀ j) (t₀ j) y)
local notation "K₀" => (fun j y => test L K (t₀ j) (t₀ j) (c j) z y)
local notation "P₀" => (fun y => Chain.root b L (K y) D y 0 (F := F))
local notation "R₀" => (fun j y => Chain.root b L (K₀ j y) D y (C j y) (F := F))

open Letter.Period.Magnetic.Insertion.Tree (Branch Template)
open Letter.Period.Magnetic.Insertion.Tree.Route (sample physical base_eq)
open Network.Flow.Mark (token)
variable {Ω : Set (Point 2)} {O : Family}
variable {v : Space J}

def exteriorSpace (J : Type) [CommRing J] (F : Network.Flow.Frame κ)
    (Ω : Set (Point 2)) (w : Family) :=
  Submodule.span J {x : Space J | ∃ O, Exterior F Ω w O ∧ x = word J O}

def attach (H : Space J →ₗ[J] J) (A : Matrix κ κ J)
    (y : Point 2) (F : Network.Flow.Frame κ) (w : Family) : Space J →ₗ[J] J :=
  let r := Letter.Period.Magnetic.Insertion.Tree.Route.sample b L H D A y F w
  H.comp (LinearMap.mul J _ r.openPart) + L.comp (LinearMap.mul J _ r.closed)

theorem attach_eq (H : Space J →ₗ[J] J) (A : Matrix κ κ J)
    (y : Point 2) (F : Network.Flow.Frame κ) (w : Family) (v : Space J) :
    attach b L D H A y F w v = outerRoot b L D H A y F w v := rfl

include hf he hp

theorem Exterior.attached (h : Exterior F Ω w O) (hw : Proper F w) :
    ∀ᶠ j in atTop, ∀ y ∈ Ω,
      attach b L D (K₀ j y) (C j y) y F w (word J O) =
        Clip.keep J (Clip.score (k₀ j y) w) * attach b L D (K y) 0 y F w (word J O) +
        Clip.cost (c j) (Clip.score (k₀ j y) w) * L (b.state L D F w * word J O) := by
  filter_upwards [root_eventually b L K D C N z hf he hp c (h.proper hw),
    h.score N z] with j hj hs y hy
  have hh := hj y
  rw [h.root_eq b L D hf,h.root_eq b L D hf,h.static b L D hf hw,hs y hy] at hh
  exact hh

theorem attached (hw : Proper F w) (hv : v ∈ exteriorSpace J F Ω w) :
    ∀ᶠ j in atTop, ∀ y ∈ Ω,
      attach b L D (K₀ j y) (C j y) y F w v =
        Clip.keep J (Clip.score (k₀ j y) w) * attach b L D (K y) 0 y F w v +
        Clip.cost (c j) (Clip.score (k₀ j y) w) * L (b.state L D F w * v) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨O,h,rfl⟩ := hv
    exact h.attached b L K D C N z hf he hp c hw
  | zero =>
    exact .of_forall fun j y _ => by simp only [map_zero,mul_zero,add_zero]
  | add x y _ _ hx hy =>
    filter_upwards [hx,hy] with j hx hy t ht
    rw [map_add,hx t ht,hy t ht,map_add,mul_add,mul_add,map_add,mul_add,add_add_add_comm]
  | smul a x _ hx =>
    filter_upwards [hx] with j hx t ht
    rw [map_smul,hx t ht,map_smul,mul_smul_comm a (b.state L D F w) x,map_smul,smul_add,
      mul_smul_comm,mul_smul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end

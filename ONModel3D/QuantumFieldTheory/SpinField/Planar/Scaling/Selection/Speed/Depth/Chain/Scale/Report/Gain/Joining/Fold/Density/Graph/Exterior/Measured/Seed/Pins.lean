module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Seed.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Input.Point
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Use the true labels of one short template as extra registered observations. They retain their original spin factors, while the arm itself uses the common measured endpoint system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Seed

open Critical Network Network.Flow Finset
open WordJet (Direction testNorm)
open Flow.Mark (Book Space Leg token placeLeg)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Matrix Topology

variable {κ A X : Type} [Fintype κ] [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n j s d k : ℕ} {F : Frame κ} {t : F.Tone} {b : Book κ} {g q : Sphere} {z : Point 2}
    {K : Reference.Channel (width m) A} {S : Finset Site} {w : Multiset Leg}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    {x y : X} {c : Site} {r : Spacing}

def pins (F : Frame κ) (g : Sphere) (j : ℕ) (w : Multiset Leg) : Finset Signal.Mark :=
  (w.map (Limb.lattice (Signal.step F j) g.1)).toFinset

omit [Fintype κ] in
theorem count (F : Frame κ) (g : Sphere) (j : ℕ) (w : Multiset Leg) :
    (pins F g j w).card ≤ w.card :=
  (Multiset.toFinset_card_le _).trans_eq (Multiset.card_map ..)

def joint (b : Book κ) (t : F.Tone) (g : Sphere) (z : Point 2) (r : Spacing) (n j : ℕ)
    (A₀ : ℕ → Point 2 → Fin 2 → (↥S → A) → Direction)
    (M : Signal.Mark → (↥S → A) → Direction) :=
  Limb.joint b t (center t g z) r n j A₀ M ∘ placeLeg (offset t g)

variable (b t g z r n j)
    (A₀ : ℕ → Point 2 → Fin 2 → (↥S → A) → Direction)
    (M : Signal.Mark → (↥S → A) → Direction)

omit [Fintype A] in
theorem matching :
    Limb.Matching F b z (Signal.step F j) r n A₀ (joint b t g z r n j A₀ M) := by
  intro i
  rw [joint,Function.comp_apply,offset_leg]
  have he (l : Leg) :
      Limb.shift (offset t g).1 (Limb.shift z l) = Limb.shift (center t g z) l :=
    Prod.ext (add_assoc _ _ _).symm rfl
  rw [he]
  exact Limb.extend_matching F b (center t g z) (Signal.step F j) r n A₀
    (M ∘ Limb.lattice (Signal.step F j) (Limb.origin t)) i

variable {b t g z r n j} (hb : TreeJet.Baseline U s (-(j:ℤ))) {T : Finset Signal.Mark}
local notation "a₀" => Signal.step F j
local notation "M₀" => Measure.pinned K d mark hb S x c T

theorem outside {l : Leg} (hp : Limb.lattice a₀ g.1 l ∈ T)
    (hs : Input.location a₀ g.1 l ∈ S)
    (hh : 4*(a₀ * Relay.Layout.level F.ratio r n).val < radius (l.1-z)) :
    joint b t g z r n j A₀ M₀ l = Input.spin F mark U s j x g S l := by
  have hn : ¬ Limb.known F b (center t g z) a₀ r n (placeLeg (offset t g) l) := by
    intro h
    have hh' := Limb.known_radius h
    rw [distance] at hh'
    exact hh.not_ge hh'
  have h : (Limb.lattice a₀ g.1 l).1 ∈ S := hs
  rw [joint,Function.comp_apply,Limb.joint,Limb.extend,ite_eq_right hn,Function.comp_apply,
    mark_eq,Measure.pinned_of_mem K d mark hb S x c hp h]
  funext v
  simp only [Input.spin,dite_eq_left h]

theorem retained (hp : pins F g j w ⊆ T) (hs : Input.support a₀ g.1 w ⊆ S)
    (hh : ∀ l ∈ w, 4*(a₀ * Relay.Layout.level F.ratio r n).val < radius (l.1-z)) :
    Limb.place (joint b t g z r n j A₀ M₀) (w.map (token Direction)).prod =
      Limb.place (Input.spin F mark U s j x g S) (w.map (token Direction)).prod := by
  rw [map_multiset_prod,map_multiset_prod,Multiset.map_map,Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun l hl => ?_)
  rw [Function.comp_apply,Function.comp_apply,Limb.place_token,Limb.place_token]
  exact outside A₀ hb (hp (Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨l,hl,rfl⟩)))
    (hs (Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨l,hl,rfl⟩))) (hh l hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Seed
end

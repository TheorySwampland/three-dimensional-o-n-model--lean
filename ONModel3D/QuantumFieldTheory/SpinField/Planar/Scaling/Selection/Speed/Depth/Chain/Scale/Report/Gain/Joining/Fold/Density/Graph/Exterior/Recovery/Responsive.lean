module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Readout

/-! The price of a physical reader may be chosen after fixing the shell window, while the history and all the table coefficients remain fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Filter Finset Network Critical WordJet
open Network.Flow (Frame Wide Tuning Fit Sphere)
open Network.Flow.Mark (Space Book)
open Selection.Path.Series (Family)
open Meet.Resolvent (Sequence)
open Reconcile.Endpoint (length)
open Meet (window depth PositiveScale)
open QFTInfra.Foundation (Point radius)
open Real (exp)
open scoped Classical Topology

variable {κ X : Type} [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w : ℕ → ℝ} {o : F.Tables} {u : Wide} {b : Book κ}
    {s j k m B : ℕ} {C : ℝ} {x : X}

set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

open Resolve
open Selection.Path Selection.Path.Series
open Move
open PowerSeries (coeff)
open Flow.Joint.Density (bridgeMatrix)
open Reconcile.Dynamic (dual)
open scoped Matrix

variable {A : Type} [Fintype A] {N : Tuning κ} {η γ : ℝ}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}

local notation "Row₀" => (κ ⊕ Fin 1) → ℝ
local notation "History" => Both (X →L[ℝ] (κ ⊕ Fin 1) → ℝ)

def amount (F : Frame κ) := (4+2*length F)*(1+length F)

def Supplied (l : Filter ℕ) (w : ℕ → ℝ) (b : Book κ) (o : F.Tables) (u : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (p : Family ℕ X (Table.Map F.Tone)) : Prop :=
  ∀ k m B : ℕ, ∀ C ≥ (1:ℝ), ∀ᶠ d in atTop, ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
    ∃ a : Reader w b o u R p s (depth w d s) k m B C x, amount F ≤ a.P

theorem Supplied.available (h : Supplied l w b o u R p) : Available l w b o u R p := by
  intro k m B C hC
  filter_upwards [h k m B C hC] with d hd
  filter_upwards [hd] with s hs x hx
  exact ⟨(hs x hx).choose⟩

def Responsive (l : Filter ℕ) (w : ℕ → ℝ) (N : Tuning κ) (mark : Fin 2 → A → ℝ)
    (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (b : Book κ) (o : F.Tables) (u : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (p : Family ℕ X (Table.Map F.Tone))
    (η : ℝ) (J : Family ℕ X (Both (X →L[ℝ] (κ ⊕ Fin 1) → ℝ))) : Prop :=
  ∀ k M : ℕ, ∀ᶠ B : ℕ in atTop, ∃ C ≥ (1:ℝ), ∃ m : ℕ,
    ∀ᶠ D : ℕ in atTop, ∀ᶠ s in l, ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∀ a : Reader w b o u R p s (depth w D s) k m B C x, amount F ≤ a.P → ∀ n ≥ k, ∀ i ≤ k, ∀ t : ℤ,
      |(t:ℝ)| ≤ (B:ℝ) * window w s →
        ‖branch t (J s i (fun _ => x)) y - weight η t • right F b a.L
          (Measured.Input.sphere F N mark U V s (depth w D s) x y)
          a.z (Read.word o u R p s n x t) (depth w B s) i t‖ ≤ w s^M

def Expressed (l : Filter ℕ) (w : ℕ → ℝ) (N : Tuning κ) (mark : Fin 2 → A → ℝ)
    (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (b : Book κ) (o : F.Tables) (u : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (p : Family ℕ X (Table.Map F.Tone))
    (γ : ℝ) (Y : Family ℕ X (Both (X →L[ℝ] (κ ⊕ Fin 1) → ℝ))) : Prop :=
  ∀ k M : ℕ, ∀ᶠ B : ℕ in atTop, ∃ C ≥ (1:ℝ), ∃ m : ℕ,
    ∀ᶠ D : ℕ in atTop, ∀ᶠ s in l, ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∀ a : Reader w b o u R p s (depth w D s) k m B C x, amount F ≤ a.P → ∀ i ≤ k, ∀ t : ℤ,
      |(t:ℝ)| ≤ (B:ℝ) * window w s →
        ‖branch t (Y s i (fun _ => x)) y - weight γ t • left F b a.L
          (Measured.Input.sphere F N mark U V s (depth w D s) x y)
          a.z (depth w B s) i t‖ ≤ w s^M


variable {Y : Family ℕ X (Both (X →L[ℝ] (κ ⊕ Fin 1) → ℝ))}

theorem Observed.responsive (h : Observed l w N mark U V b o u R p η Y) :
    Responsive l w N mark U V b o u R p η Y := by
  intro k M
  obtain ⟨C,hC,m,h⟩ := h k M
  filter_upwards [h] with B hb
  refine ⟨C,hC,m,?_⟩
  filter_upwards [hb] with D hd
  filter_upwards [hd] with s hs x y hx hy a _
  exact hs x y hx hy a

theorem Readout.expressed (h : Readout l w N mark U V b o u R p γ Y) :
    Expressed l w N mark U V b o u R p γ Y := by
  intro k M
  obtain ⟨C,hC,m,h⟩ := h k M
  filter_upwards [h] with B hb
  refine ⟨C,hC,m,?_⟩
  filter_upwards [hb] with D hd
  filter_upwards [hd] with s hs x y hx hy a _
  exact hs x y hx hy a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end

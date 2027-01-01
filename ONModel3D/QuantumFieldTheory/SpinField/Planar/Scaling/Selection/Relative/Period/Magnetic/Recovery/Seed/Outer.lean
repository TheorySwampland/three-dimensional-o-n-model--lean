module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Portion

/-! Apply the gap estimate before summing the fixed channel probabilities over the active letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open Recovery.Local (Window Margin)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open Flow.Slot (scale Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local.Point (pointMap pointMap_apply)
open Recovery.Local.Grid (selected point)
open Mark.Book (Remote)

variable {η : Wide} {γ : ℝ} {j : ℕ} {r : Room F q η γ}
    {P : Probes n F q} {Q : Probes n F u} {R : Family → Jet ℂ n}
    {V I : Values n (Mass F q)}
    {A : ℕ → Values n (Mass F q) →L[ℝ] Values n (Mass F q)}
    {h₀ : 0 ≤ q} {h : Window F q u k S a}

open Filter
open Cylinder (extent)

variable {B : Type} [Fintype B] (U : Values n (B → Mass F q)) (D : Finset Site)
    (H : (↥D → B) → Jet ℂ n) {p t : ℕ}



open Recovery.Local (letter)

variable (ha : Aperture F q v u s b a) (L : Layout F u u k)
    (hs : ∀ i, s ≤ (L.scale i).val) (K : B → (Fin k → B) → ℝ)

def outsideCell (r : Room F q η γ) (p t d : ℕ) : Values n (B → Mass F u) :=
  fun i c => ∑ x, K c x • slab U D H r p t (ha.margin.window L hs).window
    (fun j => letter U (x j)) b d i

variable {U D H}

theorem Samples.outside (e : Samples U D H r p t a b Q V) :
    Small (letterKernel Q) (fun d => outsideCell U D H ha L hs K r p t d -
      ha.margin.forcing η r.fit.one r.upper V U L hs K) := by
  refine small_letters fun c => ?_
  let h := (ha.margin.window L hs).window
  let J (x : Fin k → B) (j : Fin k) := letter U (x j)
  have hl (x : Fin k → B) :=
    (e h (Local.Grid.regular_core (ha.margin.positive.trans ha.margin.inner) L)
      (ha.core L hs) (J x)).smul (K c x)
  have he (d : ℕ) :
      letter (outsideCell U D H ha L hs K r p t d -
        ha.margin.forcing η r.fit.one r.upper V U L hs K) c =
      ∑ x, K c x • (slab U D H r p t h (J x) b d -
        h.column η r.fit.one r.upper V (J x)) := by
    funext i
    simp only [letter,Pi.sub_apply,outsideCell,Margin.forcing,Finset.sum_apply,
      Pi.smul_apply,smul_sub,Finset.sum_sub_distrib]
    rfl
  simp only [he]
  exact Small.sum fun x _ => hl x


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end

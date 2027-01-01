module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Noise

/-! Define the local lattice contribution directly by the finite packed cylinder. At every sufficiently deep level it is the shrink of one fixed graph. -/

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



def gridWord (r : Room F q η γ) (p t d : ℕ) : Values n (Mass F q) :=
  let j := p * (d-t)
  if hf : (scale F j).val * (extent D + q) ≤ q then pack η r.fit.one r.upper U D j hf H else 0

def sampleAt (r : Room F q η γ) (p t : ℕ) (h : Window F q u k S a)
    (W : Fin k → Values n (Mass F q)) (b : ℝ) (d : ℕ) (i : Site) :=
  onRegion (fun y => pointMap h η r.fit.one r.upper W y (gridWord U D H r p t d))
    (point ((b^d)⁻¹) i)

def slab (r : Room F q η γ) (p t : ℕ) (h : Window F q u k S a)
    (W : Fin k → Values n (Mass F q)) (b : ℝ) (d : ℕ) :=
  ∑ i ∈ selected ((b^d)⁻¹) S, sampleAt U D H r p t h W b d i

theorem gridWord_eq (r : Room F q η γ) (p d t : ℕ)
    (hf : (scale F (p*(d-t))).val * (extent D + q) ≤ q) :
    gridWord U D H r p t d = pack η r.fit.one r.upper U D (p*(d-t)) hf H := by
  unfold gridWord
  dsimp only
  rw [dite_eq_left hf]

theorem gridWord_shrink (r : Room F q η γ) (p j d t : ℕ)
    (hf : (scale F (p*j)).val * (extent D + q) ≤ q) :
    gridWord U D H r p t (d+(j+t)) =
      shrinkJet r (p*d) (pack η r.fit.one r.upper U D (p*j) hf H) := by
  have hh := fits_add D (p*j) (p*d) hf ((by norm_num : (0:ℝ) ≤ 1/3).trans r.lower)
  unfold shrinkJet
  rw [shrink_pack r U D (p*j) (p*d) hf hh,gridWord]
  dsimp only
  rw [← Nat.add_assoc,Nat.add_sub_cancel,Nat.add_comm d j,Nat.mul_add,dite_eq_left hh]

theorem sampleAt_value (r : Room F q η γ) (p j t : ℕ)
    (hf : (scale F (p*j)).val * (extent D + q) ≤ q)
    (h : Window F q u k S a) (W : Fin k → Values n (Mass F q))
    (d : ℕ) (hd : j+t ≤ d) (i : Site) :
    sampleAt U D H r p t h W b d i =
      gridValue r (pack η r.fit.one r.upper U D (p*j) hf H) h W b p (j+t) d i := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm (j+t),sampleAt,gridWord_shrink U D H r p j m t hf,gridValue,Nat.add_sub_cancel]

def Samples (r : Room F q η γ) (p t : ℕ) (a : Spacing) (b : ℝ)
    (Q : Probes n F u) (V : Values n (Mass F q)) :=
  ∀ {k : ℕ} {S : Set (Point 2)} (h : Window F q u k S a), Local.Grid.Regular S →
    Clearance h → ∀ W : Fin k → Values n (Mass F q),
    Small (kernel Q) (fun d => slab U D H r p t h W b d - h.column η r.fit.one r.upper V W)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end

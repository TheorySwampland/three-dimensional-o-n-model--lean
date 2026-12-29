module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Refined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Inside

/-! Physical coordinates attached to one drawing of open holes. The four-hole
action preserves commutation of separated algebras inside the large square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set
open Recovery.Plane.Arm.Product (Chart Code Refinement)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_mono)
open UniqueCFT.GNS.Spectrum.Completion (Generated)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open Contact (openSquare)

variable {ι : Type*} [Fintype ι]
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Coordinates in which each one-hole record commutes with the full
algebra of every other hole. -/
structure Drawing (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (j : E →ₗᵢ[ℂ] H)
    (D : VonNeumannAlgebra H) (g : ι → Halo) (t : ℝ) where
  q : Chart ι Code Code
  e : Recovery.Plane.Arm.Product.Coordinates q Ω j
  multipliers : e.In D
  remote : ∀ i k, i ≠ k → ∀ s hs,
    e.U.conjStarAlgEquiv (q.side i s hs) ∈ (M ((g k).hole t)).commutant

variable {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {j : E →ₗᵢ[ℂ] H} {D : VonNeumannAlgebra H}
    {r : ℝ} {hr : 0 < r} {t : ℝ}

/-- A five-hole drawing refining the four-hole drawing, with the slice
dichotomy for the grouping determined by the order of the two inner squares. -/
structure Fine (d : Drawing Ω M j D (fun i => (big r hr i).halo) t) (P Q : Tile) (high : Bool) where
  p : Drawing Ω M j D (fun i => (cut r hr P Q i).halo) t
  slices : p.q.Slices (splitPair high)
  record : Refinement d.q p.q parts
  agrees : record.toRecords.Agrees d.e p.e

variable {d : Drawing Ω M j D (fun i => (big r hr i).halo) t}

theorem Fine.separated (G : Generated M) (ht : t ∈ Ioo (0:ℝ) 1) (hs : Sections d.q)
    {P Q : Tile} {high : Bool} (h : Fine d P Q high) (hPQ : M P.small ≤ (M Q.small).commutant)
    {f : Code → Phase} (hf : Admissible d.q f) :
    conjugate (act d.e hf) (M P.small) ≤ (M Q.small).commutant := by
  have hsub (S : Tile) : M S.small ≤ M (S.halo.hole t) :=
    G.mono (subset_closure.trans (S.bounds ht).1)
  refine refined_locality h.record d.e h.p.e hs h.agrees high h.slices hPQ ?_ ?_ hf
  · intro i hi s hs'
    exact anti (hsub P) (h.p.remote i 0 hi s hs')
  · intro s hs'
    exact anti (hsub Q) (h.p.remote 0 1 (by decide) s hs')

/-- The balanced phases preserve commutation throughout the large square. -/
theorem interior (G : Generated M)
    (hloc : ∀ {A B : Set ℂ}, IsOpen B → Disjoint A B → M A ≤ (M B).commutant)
    (ht : t ∈ Ioo (0:ℝ) 1) (hs : Sections d.q)
    (hfine : ∀ (i k : ℕ) (high : Bool), closure (basis i).large ⊆ openSquare 0 (2*r) →
      closure (basis k).large ⊆ openSquare 0 (2*r) → (basis i).Before high (basis k) →
      Nonempty (Fine d (basis i) (basis k) high))
    {f : Code → Phase} (hf : Admissible d.q f)
    {X Y : Set ℂ} (hX : IsOpen X) (hY : IsOpen Y) (hXr : X ⊆ openSquare 0 (2*r))
    (hYr : Y ⊆ openSquare 0 (2*r)) (hXY : Disjoint X Y) :
    conjugate (act d.e hf) (M X) ≤ (M Y).commutant := by
  refine basis_generate G _ (openSquare 0 (2*r)) ?_ hX hY hXr hYr hXY
  intro i k hi hk hik
  have hsmall (S : Tile) : S.small ⊆ S.large := fun w hw =>
    ⟨hw.1.trans (by linarith [S.pos]), hw.2.trans (by linarith [S.pos])⟩
  have hdis : Disjoint (basis i).small (basis k).small :=
    hik.mono ((hsmall _).trans subset_closure) ((hsmall _).trans subset_closure)
  obtain ⟨high,h | h⟩ := Tile.before_of_disjoint hik
  · obtain ⟨w⟩ := hfine i k high hi hk h
    exact w.separated G ht hs (hloc (Contact.openSquare_open _ _) hdis) hf
  · obtain ⟨w⟩ := hfine k i high hk hi h
    have he := w.separated G ht hs (hloc (Contact.openSquare_open _ _) hdis.symm) hf.inv
    exact reversed ((act_inv d.e hf) ▸ he)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end

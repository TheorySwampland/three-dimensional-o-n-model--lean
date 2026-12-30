module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Program

/-! The terminal graph value and the inverse entries used in the
measured tree are exactly the ones in the short-unit program. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Equator.Rigid (axialUnit)
open Network.Eliminate (Label sampleMesh low pointVector realize)
open Network.Eliminate.Wall (Test Outer row channel)
open scoped Topology Ring
open Network.Eliminate.Origin (Middle)
open Network.Eliminate.Sample (Exterior)
open Letter.Packet.Field.Radial (System)
open Cut Network.Diagram Finset
open QFTInfra.Foundation (Point)
open Stress.Insertion.Radial (Word)
open Stress.Fixed.Construction.ContactGrid (spinWord)
open Cut.Lattice (wall atMark Covered)
open scoped Classical

variable {s : Shape} {κ : Type} [Fintype κ] {a b : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {R : Spacing} (τ : Spacing) {T A : ℝ} {B : ℕ} {x : Data s}
    {Q : FieldLaw 2} {Δ z : ℝ} [FiniteDimensional ℝ (low Q Δ z)]
    (e : OrthonormalBasis κ ℝ (low Q Δ z)) (c : κ → Label a b →₀ ℝ)
    (d : κ → Exterior →₀ ℝ)

omit [Fintype κ] in
theorem matrix (Δ : ℝ) (i : Chain s) (j : ℕ)
    (hc : Covered R c (wall R T B x i j)) :
    ((diagram τ c d Δ s).wall i j).matrix (RingHom.id ℝ) (raw hν τ R T B x) =
      Lattice.gram ν (inner hν R τ Δ c (wall R T B x i j))
        (outer hν R τ Δ d (wall R T B x i j)) := by
  ext k l
  let W := (diagram τ c d Δ s).wall i j
  let o := Tree.anchor T x (.inr i)
  let N : Key s κ → ℝ := fun _ => 0
  have ho : (W.outside k).plain := fun _ => rfl
  have hi : (W.inside l).plain := fun _ => rfl
  have hs := Lattice.shifted (N := N) hν (field_bounded hν R τ T B x) o (W.outside k) (W.inside l)
    (outer hν R τ Δ d (wall R T B x i j) k).property
    (inner hν R τ Δ c (wall R T B x i j) l).property.1
    (outside hν τ c d Δ i j _ k) (inside hν τ c d Δ i j hc _ l)
  rw [Lattice.closed,Program.finish_eq (ho.mul hi)] at hs
  exact hs

theorem paid [DecidableEq κ] (i : Chain s) (j : ℕ)
    (hc : Covered R c (wall R T B x i j)) {M C E : ℝ}
    (h : Height.Effective e ν M C E B (wall R T B x i j)
      (inner hν R τ Δ c (wall R T B x i j)) (outer hν R τ Δ d (wall R T B x i j))) :
    let U := Matrix.of fun k l => inverseAt hν τ e c d R T B x (i,j,k,l)
    ((diagram τ c d Δ s).wall i j).matrix (RingHom.id ℝ) (raw hν τ R T B x) * U = 1 ∧
      Meet.Graph.Entries WordJet.realNorm U 2 := by
  intro U
  rw [matrix hν τ c d Δ i j hc]
  exact ⟨Lattice.gram_gate e _ _ h.unit,Lattice.gate_entries e _ _ h.inverse⟩

variable {l : Filter ℕ} {s₀ ℓ : ℝ} {w J : ℕ → ℝ}

theorem labels (hw : Meet.PositiveScale l w) (hc : Common l w J) (hl : l ≤ atTop)
    (hℓ : 0 < ℓ) (hA : 32 ≤ A) (hB : A^2 < (B:ℝ)) (hR : R.val ≤ 1)
    (hRA : 2 ≤ R.val * A) (hb : b < R.val)
    (Φ : Flow.Frame κ) (hΦ : Φ.protect = A) (hΦ' : Φ.ratio.val = (B:ℝ)) :
    ∀ᶠ n in l, ∀ t : Φ.Tone, Φ.size t ≤ Meet.Weight.threshold w J n →
      actual hν τ e c d R (time s₀ ℓ n) A B (Tree.drawing t.val.val) =
        Tree.atTone hν e (inner hν R τ Δ c) (outer hν R τ Δ d) R (time s₀ ℓ n) A B Φ t := by
  have hp := Lattice.window c (s₀ := s₀) hw hc hl hℓ hA hB hR hRA hb (Tree.scope Φ)
  have ha := (Meet.Weight.separation hw hc.nonneg hc.room).2.1.bound one_pos
  filter_upwards [hp,ha] with n hn hi t ht
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hi
  have hs := ht.trans ((le_abs_self _).trans hi)
  obtain ⟨hf,hh⟩ := hn _ (Tree.valid_tone hA hB Φ hΦ hΦ' t) (Tree.drawing_within hΦ' t hs)
  exact actual_eq hν τ e c d hf hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Series

/-! The inverse used in the measured lattice program is an inverse of
the matrix of ordinary mixed words. Its entries cost at most two on
an effective wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open Critical Network Diagram Eliminate
open QFTInfra.Foundation (Point)
open Stress.Insertion.Radial (Word)
open Finset
open scoped Classical
open Filter MeasureTheory NonGaussian Stress.Fixed
open Equator.Rigid (axialUnit)
open Stress.Fixed.Construction.ContactGrid (spinWord)
open Network.Eliminate.Wall (Test Outer)
open scoped Ring

variable {s : Shape} {κ : Type} [Fintype κ] {a b u v : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {R : Spacing} {T A : ℝ} {B : ℕ} {x : Data s}
    {Q : FieldLaw 2} {Δ z : ℝ} [FiniteDimensional ℝ (low Q Δ z)]
    (e : OrthonormalBasis κ ℝ (low Q Δ z)) (c : κ → Label a b →₀ ℝ)
    (d : κ → Label u v →₀ ℝ)

namespace Lattice

def raw (R : Spacing) (T : ℝ) (B : ℕ) (x : Data s) (w : Multiset (Atom s)) : ℝ :=
  ∫ σ, (w.map (fun i => field hν R T B x i σ)).prod ∂ν.toMeasure

omit [Fintype κ] in
theorem matrix (Δ : ℝ) (i : Chain s) (j : ℕ)
    (hc : Covered R c (wall R T B x i j)) :
    ((scheme Δ c d s).wall i j).matrix (RingHom.id ℝ) (raw hν R T B x) =
      gram ν (inside hν R c (wall R T B x i j)) (outside hν R Δ d (wall R T B x i j)) := by
  ext k l
  let W := (scheme Δ c d s).wall i j
  let o := Tree.anchor T x (.inr i)
  let N : Key s κ → ℝ := fun _ => 0
  have ho : (W.outside k).plain := fun _ => rfl
  have hi : (W.inside l).plain := fun _ => rfl
  have hs := shifted (N := N) hν (field_bounded hν R T B x) o (W.outside k) (W.inside l)
    (outside hν R Δ d (wall R T B x i j) k).property
    (inside hν R c (wall R T B x i j) l).property.1
    (outside_eq hν R T B x Δ c d i j _ k) (inside_eq hν R T B x Δ c d i j hc _ l)
  rw [closed,Program.finish_eq (ho.mul hi)] at hs
  exact hs

theorem gate_entries {r : ℕ} (F : κ → Test r) (G : κ → Outer)
    (h : ‖(Eliminate.Wall.channel e ν F G)⁻¹ʳ‖ ≤ 2) :
    Meet.Graph.Entries WordJet.realNorm (gate e ν F G) 2 := by
  intro i j
  rw [WordJet.realNorm_eq]
  refine (abs_real_inner_le_norm (e i) ((Eliminate.Wall.channel e ν F G)⁻¹ʳ (e j))).trans ?_
  rw [e.orthonormal.1,one_mul]
  exact ((Eliminate.Wall.channel e ν F G)⁻¹ʳ).le_of_opNorm_le_of_le h
    (e.orthonormal.1 j).le |>.trans_eq (mul_one _)

theorem paid [DecidableEq κ] (i : Chain s) (j : ℕ)
    (hc : Covered R c (wall R T B x i j)) {M C E : ℝ}
    (h : Height.Effective e ν M C E B (wall R T B x i j)
      (inside hν R c (wall R T B x i j)) (outside hν R Δ d (wall R T B x i j))) :
    let U := Matrix.of fun k l => inverseAt hν e c d R T B x (i,j,k,l)
    ((scheme Δ c d s).wall i j).matrix (RingHom.id ℝ) (raw hν R T B x) * U = 1 ∧
      Meet.Graph.Entries WordJet.realNorm U 2 := by
  intro U
  rw [matrix hν c d Δ i j hc]
  exact ⟨gram_gate e _ _ h.unit, gate_entries e _ _ h.inverse⟩

theorem target (scale : ℝ) (hx : Tree.Fits R T A B x)
    (h : ∀ i : Chain s, ∀ j < s.2.2 i+1, Covered R c (wall R T B x i j))
    (U : Slot (Atom s) (Key s κ) → Meet.Graph.Slot)
    (hu : ∀ w, (U (.inl w)).actual = raw hν R T B x w)
    (hv : ∀ v, (U (.inr v)).actual = inverseAt hν e c d R T B x v) :
    (((scheme Δ c d s).program A B x).assembly U scale).target =
      scale * Tree.read hν e (inside hν R c) (outside hν R Δ d) R T A B x := by
  have he : (fun t => (U t).actual) =
      factors ν (field hν R T B x) (inverseAt hν e c d R T B x) := by
    funext t
    rcases t with w | v
    · exact hu w
    exact hv v
  rw [Program.target,he,← actual_eq hν e c d hx h]
  rfl

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end

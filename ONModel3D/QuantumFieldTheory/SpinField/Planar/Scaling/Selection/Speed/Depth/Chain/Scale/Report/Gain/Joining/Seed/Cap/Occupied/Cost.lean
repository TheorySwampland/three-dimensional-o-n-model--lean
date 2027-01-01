module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Board
import Mathlib.Tactic.Positivity

/-! Lift the genuine two-sided multilinear table to the polynomial
space of the pressure board. Only original letters are read at
the terminal layer, with one product on each compatible support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Spherical.Pressure
open Spherical.Projection (Canvas)
variable {X V : Type} [Fintype X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {c : Canvas X} {ι : V →L[ℝ] ↥(c.space ℂ G)} {σ : V →L[ℝ] V}
    {J : Type} {Y : J → Type} {t : Word.Board c ι σ Y} {x : V} {P U : Portion t.layer}
    {q H A R : ℝ}

abbrev Forms (G : Finset X → Type) [∀ i, NormedAddCommGroup (G i)]
    [∀ i, NormedSpace ℂ (G i)] :=
  ∀ s u : Finset (Finset X), ContinuousMultilinearMap ℂ (fun i : s => G i.val)
    (ContinuousMultilinearMap ℂ (fun i : u => G i.val) ℂ)

def paired (t : Word.Board c ι σ Y) (f : Forms G) : Pair t.layer :=
  Word.extract Function.Embedding.inl (fun s v =>
    Word.extract Function.Embedding.inl (fun u w => f s u v w))

omit [Fintype X] in
theorem paired_prod (f : Forms G) (s u : Finset (Finset X))
    (y z : ∀ i, G i) :
    paired t f (∏ i ∈ s, MvPolynomial.X (Function.Embedding.inl ⟨i,y i⟩ : Word.Letter G Y))
      (∏ i ∈ u, MvPolynomial.X (Function.Embedding.inl ⟨i,z i⟩ : Word.Letter G Y)) =
      f s u (fun i => y i.val) (fun i => z i.val) := by
  erw [paired,Word.extract_prod,Word.extract_prod]

omit [Fintype X] in
theorem paired_term (f : Forms G) (x : V) (s u : Finset (Finset X)) :
    paired t f (∏ i ∈ s, t.layer.graph x i) (∏ i ∈ u, t.layer.graph x i) =
      f s u (fun i => c.atSet ℂ G i.val (ι x)) (fun i => c.atSet ℂ G i.val (ι x)) :=
  paired_prod (t := t) f s u (fun i => c.atSet ℂ G i (ι x)) (fun i => c.atSet ℂ G i (ι x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end

/-! At the last layer bound the actual occupied products by the
multilinear norm and pay one last row charge per cell. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Spherical.Pressure
open Spherical.Projection (Canvas)
variable {X V : Type} [Fintype X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {c : Canvas X} {ι : V →L[ℝ] ↥(c.space ℂ G)} {σ : V →L[ℝ] V}
    {J : Type} {Y : J → Type} {t : Word.Board c ι σ Y} {x : V} {P U : Portion t.layer}
    {q H A R : ℝ}

theorem total (t : Word.Board c ι σ Y) (ht : Fintype.card X ≤ t.count)
    (hx : ‖ι x‖ ≤ R) :
    ∑ i ∈ c.live, ‖c.atSet ℂ G i (ι x)‖ ≤ t.count * R := by
  have hp := (norm_nonneg _).trans hx
  refine (Gas.volume (fun i => norm_nonneg (c.atSet ℂ G i (ι x)))
    c.live univ id ?_ (fun y _ => (c.root_bound ℂ G (ι x) y).trans hx)).trans ?_
  · intro i hi
    obtain ⟨y,hy⟩ := c.active _ hi
    exact ⟨y,mem_univ _,hy⟩
  rw [card_univ]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hp

omit [Fintype X] in
theorem norm_term (f : Forms G) (s u : Finset (Finset X)) (x : V) :
    ‖paired t f (∏ i ∈ s, t.layer.graph x i) (∏ i ∈ u, t.layer.graph x i)‖ ≤
      ‖f s u‖ * (∏ i ∈ s, ‖c.atSet ℂ G i (ι x)‖) * ∏ i ∈ u, ‖c.atSet ℂ G i (ι x)‖ := by
  rw [paired_term,← prod_attach s (fun i => ‖c.atSet ℂ G i (ι x)‖),
    ← prod_attach u (fun i => ‖c.atSet ℂ G i (ι x)‖)]
  exact ((f s u _).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((f s u).le_opNorm _)
    (prod_nonneg fun _ _ => norm_nonneg _))

theorem limit (f : Forms G) (ht : Fintype.card X ≤ t.count)
    (hx : ‖ι x‖ ≤ R) (ha : t.count * R ≤ A)
    (hf : ∀ s : Finset (Finset X), s ∈ t.layer.G.families P.domain →
      ∀ u : Finset (Finset X), u ∈ t.layer.G.families U.domain → ‖f s u‖ ≤ H*q) :
    Limit t.layer x P U (paired t f) H A q := by
  refine ⟨fun i : Finset X => ‖c.atSet ℂ G i (ι x)‖,fun i : Finset X => norm_nonneg (c.atSet ℂ G i (ι x)),
    (total t ht hx).trans ha,?_⟩
  intro s hs u hu
  change Finset (Finset X) at s u
  exact (norm_term (t := t) f s u x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hf s hs u hu) (prod_nonneg fun _ _ => norm_nonneg _))
    (prod_nonneg fun _ _ => norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end

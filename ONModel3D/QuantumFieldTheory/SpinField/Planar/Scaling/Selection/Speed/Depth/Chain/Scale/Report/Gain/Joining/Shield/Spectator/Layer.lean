module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Bound

/-! A bounded observation can be made at the root or in a hole at any level. Only its own layer requires extra support data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open scoped Topology Classical
open Network.Eliminate (low)
variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)]
    (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) (F : ∀ i, κ → Test i) (G : ℕ → κ → Outer)
    (h : Fits R T A B x)

structure Layer (R : Spacing) (T A : ℝ) (B : ℕ) (x : Data s) where
  read : Option (Branch s) → Observable
  supports : Option (Branch s) → Set Site
  measured : ∀ i, Measurable (read i)
  unit : ∀ i σ, |read i σ| ≤ 1
  localizes : ∀ i, DependsOn (read i) (supports i)
  inside : ∀ i, supports (some i) ⊆ box (entry R T B x i)
  clear : ∀ i j, j ∈ kids A B x i → Disjoint (supports (some i))
    (move (offset T x i j) (box (exitAt R T B x j - 1)) : Set Site)
  outside : ∀ i ∈ roots A B x, Disjoint (supports none)
    (move (anchor T x i) (box (exitAt R T B x i - 1)) : Set Site)

variable (z : Layer R T A B x)

def join (i : Branch s) (X : Family R T B x) : Test (entry R T B x i) :=
  ⟨fun σ => z.read (some i) σ * (merge h i X).val σ,
    (IsBoundedObservable.mul (X := z.read (some i))
      ⟨z.measured _,1,z.unit _⟩ (merge h i X).property.1), by
      intro σ τ he
      exact congrArg₂ (· * ·) ((z.localizes (some i)).mono (z.inside i) he)
        ((merge h i X).property.2 he)⟩

def mean (ν : Collision.State) (z : Layer R T A B x) (X : Family R T B x) :=
  ∫ σ, (∏ i ∈ roots A B x, (X i).val (StatisticalMechanics.shift (anchor T x i) σ)) *
    z.read none σ ∂ν.toMeasure

theorem merge_bound : ∃ C ≥ (1:ℝ),
    ∀ {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
      (h : Fits R T A B x) (z : Layer R T A B x) (X : Family R T B x),
    (∀ i, prediction (join h z i X).val (entry R T B x i) ≤
      C^(kids A B x i).card * ∏ j ∈ kids A B x i, Tree.cost X j) ∧
    ∀ {ν : Collision.State}, IsFreeBoundaryState betaChi ν →
      |mean ν z X| ≤ C^(roots A B x).card * ∏ j ∈ roots A B x, Tree.cost X j := by
  obtain ⟨C,hC,h₁⟩ := predict
  obtain ⟨D,hD,h₂⟩ := Zoom.observed_product
  refine ⟨max C D,hC.trans (le_max_left C D),?_⟩
  intro s B R A T x h z X
  constructor
  · intro i
    have hb := h₁ (kids A B x i) (offset T x i) (exitAt R T B x) (h.entry_pos i)
      (fun j _ => h.exit_pos j) (h.disjoint (some i) (anchor T x i)) (fun _ hj => h.subset hj)
      (fun j => (X j).val) (fun j _ => (X j).property.1) (fun j _ => (X j).property.2)
      _ (z.measured (some i)) (z.unit _) _ (z.localizes _) (z.clear i)
    exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hC)
      (le_max_left C D) _) (prod_nonneg fun _ _ => prediction_nonneg _ _))
  intro ν hν
  have hd := h.disjoint none 0
  simp only [sub_zero] at hd
  have hb := h₂ hν (roots A B x) (anchor T x) (exitAt R T B x) (fun i _ => h.exit_pos i)
    hd (fun i => (X i).val) (fun i _ => (X i).property.1) (fun i _ => (X i).property.2)
    _ (z.measured none) (z.unit _) _ (z.localizes _) z.outside
  exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hD)
    (le_max_right C D) _) (prod_nonneg fun _ _ => prediction_nonneg _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end

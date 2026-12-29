module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Difference
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Color

/-! Rotating the spins and Gaussian color coordinates together
preserves each rooted report at the actual temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

local notation "Ω" => SpinConfiguration 2
local notation "Rotation" => (SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)

namespace Update

variable {I : Type} [Fintype I] {T : Grid.Table I}

private theorem posterior_turn (d : Length.Band) (hT : Grid.ColorCovariant T)
    (O : Rotation) (y : I × Fin 2 → ℝ) {X Y : Observable}
    (hX : ∀ σ, Y (rotateConfig O σ) = X σ) :
    Posterior.posterior (XY.freeState d) T.signal (Posterior.turn I O y) Y =
      Posterior.posterior (XY.freeState d) T.signal y X := by
  have hp := (Length.input d).symmetric O
  have he (g : Observable) := hp.integral_comp (rotateConfig O).measurableEmbedding g
  unfold Posterior.posterior
  rw [← he (fun σ => Y σ * Posterior.likelihood T.signal (Posterior.turn I O y) σ),
    ← he (Posterior.likelihood T.signal (Posterior.turn I O y))]
  change (∫ σ, Y (rotateConfig O σ) *
      Posterior.likelihood T.signal (Posterior.turn I O y) (rotateConfig O σ)
        ∂(XY.freeState d).toMeasure) /
    (∫ σ, Posterior.likelihood T.signal (Posterior.turn I O y) (rotateConfig O σ)
      ∂(XY.freeState d).toMeasure) = _
  simp only [hX,Posterior.likelihood_turn O (hT.signal O)]

private theorem mixed_turn (d : Length.Band) (hT : Grid.ColorCovariant T)
    (O : Rotation) (y : I × Fin 2 → ℝ) :
    ∀ (n : ℕ) (i : Fin n → I) (b : Fin n → Posterior.Axis),
      Posterior.mixed (XY.freeState d) T.signal T.velocity (Posterior.turn I O y) n i b =
        Posterior.mixed (XY.freeState d) T.signal T.velocity y n i b := by
  let q := Posterior.score T.signal T.velocity
  let E := fun z => Posterior.posterior (XY.freeState d) T.signal z
  have ht := Posterior.score_turn O (hT.signal O) (hT.velocity O) y
  have h₁ (i : I) (a : Posterior.Axis) :
      E (Posterior.turn I O y) (q (Posterior.turn I O y) i a) = E y (q y i a) :=
    posterior_turn d hT O y (ht i a)
  have h₂ (i j : I) (a b : Posterior.Axis) :
      E (Posterior.turn I O y) (q (Posterior.turn I O y) i a * q (Posterior.turn I O y) j b) =
        E y (q y i a * q y j b) := by
    apply posterior_turn d hT O
    simp only [q,Pi.mul_apply,ht,implies_true]
  have h₃ (i j k : I) (a b c : Posterior.Axis) :
      E (Posterior.turn I O y) (q (Posterior.turn I O y) i a * q (Posterior.turn I O y) j b *
        q (Posterior.turn I O y) k c) = E y (q y i a * q y j b * q y k c) := by
    apply posterior_turn d hT O
    simp only [q,Pi.mul_apply,ht,implies_true]
  dsimp only [E,q] at h₁ h₂ h₃
  rintro (_ | (_ | (_ | (_ | n)))) i b
  · rfl
  · rfl
  · simp only [Posterior.mixed,h₁,h₂]
  · simp only [Posterior.mixed,h₁,h₂,h₃]
  · rfl

private theorem root_rotate (d : Length.Band) (hT : Grid.ColorCovariant T)
    (M : ℝ) (p : Part) (O : Rotation) (σ : Ω) :
    Grid.root (XY.freeState d) M p T (rotateConfig O σ) = Grid.root (XY.freeState d) M p T σ := by
  unfold Grid.root
  conv_lhs => rw [← (Posterior.noise_turn I O).integral_comp']
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [Grid.strain,Grid.chain,Posterior.report_turn O (hT.signal O),
    mixed_turn d hT O (Grid.report T σ ξ)]

private theorem table_color (N : Nets) (W : Grid.Window) (ν : Grid.Law)
    (ω : Sample) (i : Nets.Label) (S : Finset Nets.Label) (hi : i ∈ S) :
    Grid.ColorCovariant (N.table W ν ω i S hi) where
  signal O j σ := W.channel_rotate ν N.reach N.k (N.length j.val.1) ω.1 (N.height ω j)
    (N.point ω j - Grid.embed (N.anchor ω i)) none O σ
  velocity O j b σ := by
    let v (τ : Ω) : SpinSpace 2 := WithLp.toLp 2 fun a => N.readChannel W ν ω i j (some b) a τ
    have h : v (rotateConfig O σ) = O (v σ) :=
      W.channel_rotate ν N.reach N.k (N.length j.val.1) ω.1 (N.height ω j)
        (N.point ω j - Grid.embed (N.anchor ω i)) (some b) O σ
    change N.factor i j b • v (rotateConfig O σ) = O (N.factor i j b • v σ)
    rw [map_smul,h]

private theorem read_rotate (N : Nets) (W : Grid.Window) (d : Length.Band) (p : Part)
    (ω : Sample) (i : Nets.Label) (S : Finset Nets.Label) (O : Rotation) (σ : Ω) :
    N.read W (XY.freeState d) p ω i S (rotateConfig O σ) =
      N.read W (XY.freeState d) p ω i S σ := by
  by_cases hi : i ∈ S
  · rw [Nets.read,dite_eq_left hi]
    change Grid.centered _ _ (rotateConfig O (moveSpin (N.anchor ω i) σ)) =
      Grid.centered _ _ (moveSpin (N.anchor ω i) σ)
    simp only [Grid.centered,root_rotate d (table_color N W (XY.freeState d) ω i S hi)]
  · simp only [Nets.read,dite_eq_right hi,Pi.zero_apply]

theorem changes_rotate (N : Nets) (b : Bool) (W : Grid.Window) (d : Length.Band)
    (p : Part) (ω : Sample) (u : Site) (O : Rotation) (σ : Ω) :
    N.changes W (XY.freeState d) p b ω u (rotateConfig O σ) =
      N.changes W (XY.freeState d) p b ω u σ := by
  let V := (N.overlay W (XY.freeState d) p).update b
  have h (i : Nets.Label) (S : Finset Nets.Label) : V.read ω i S (rotateConfig O σ) =
      V.read ω i S σ := read_rotate N W d p ω i _ O σ
  change V.stage.incoming ω u (rotateConfig O σ) = V.stage.incoming ω u σ
  simp only [Stage.incoming,Finset.sum_apply,Mesh.Root.Update.stage,ite_apply,increment,Pi.sub_apply,
    h,Pi.zero_apply]

theorem difference_rotate (N : Nets) (W : Grid.Window) (d : Length.Band) (p : Part)
    (u : Site) (O : Rotation) (σ : Ω) :
    N.difference W (XY.freeState d) p u (rotateConfig O σ) =
      N.difference W (XY.freeState d) p u σ := by
  have h (b : Bool) : N.restored W (XY.freeState d) p b u (rotateConfig O σ) =
      N.restored W (XY.freeState d) p b u σ := by
    simp only [Nets.restored,restore,mean,Pi.smul_apply,smul_eq_mul]
    exact congrArg (N.intensity b * ·)
      (integral_congr_ae (.of_forall fun ω => changes_rotate N b W d p ω u O σ))
  exact congrArg₂ (· - ·) (h true) (h false)

end Update

namespace Design

theorem raw_rotate (d : Design) (b : Length.Band) (a : Spacing) (j : ℕ) (p : Part)
    (O : Rotation) (σ : Ω) :
    d.raw b a j p (rotateConfig O σ) = d.raw b a j p σ := by
  simp only [raw,Grid.Plan.scalars,Grid.raw,Grid.centered]
  apply congrArg ((d.k:ℝ)^3 * (span a j)⁻¹ ^ 3 * ·)
  refine integral_congr_ae (.of_forall fun ω => congrArg (· - _) ?_)
  exact Update.root_rotate b (Grid.Net.table_color _ _ _ _ _ _ ω) _ p O σ

end Design

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

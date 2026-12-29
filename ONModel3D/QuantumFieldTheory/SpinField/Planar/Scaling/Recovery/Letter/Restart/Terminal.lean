module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Rule

/-! A fixed stochastic kernel on all the leaf letters defines
one magnetic row at the terminal scale. Its readout is exact
before passing to the limit if the measured multiplier is kept. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart

open MeasureTheory Filter Critical NonGaussian Scaling Layer.Match Layer.Band
open Layer.Band.Tree (combine child one)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {T : (I → ℝ) → Law A}
    {r : ℕ} {C Δ : ℝ} {f : I → RealTest}
    (j : I → Fin 2) (hT : Draw.Stable T C)
    (K : Site → Word A r → Law (B × Tag.Bits)) (b : Fin 2)

def row (Δ : ℝ) (f : I → RealTest) (j : I → Fin 2) (hT : Draw.Stable T C)
    (K : Site → Word A r → Law (B × Tag.Bits)) (b : Fin 2) : Sphere.Row where
  index := ↥(box r) × I
  color k := j k.2
  test k := tile Δ r k.1 (f k.2)
  rule := rule T (K 0) b
  continuous := rule_continuous hT (K 0) b

theorem row_local (Δ : ℝ) (hf : ∀ i, Stair.Interior (f i)) :
    (row Δ f j hT K b).localCell :=
  ⟨fun k => compact (tile_interior Δ r k.1 (hf k.2)),
    fun k => tile_interior Δ r k.1 (hf k.2)⟩

theorem row_bound (Δ : ℝ) (f : I → RealTest) : (row Δ f j hT K b).bounded :=
  fun _ => rule_bound T (K 0) b _

theorem leaf_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : ∀ i, Stair.Interior (f i)) (L : ℕ) (σ : Ω) (Δ : ℝ) :
    let P := Stair.sensor ν 0 L f j T hT.continuous
    let D := combine r L
    let a := Stair.multiplier ν r L ((width r:ℝ)^Δ)
    Tag.average (one P r K).output b σ =
      (row Δ f j hT K b).apply (a • Sphere.sample ν S D σ) := by
  intro P D a
  let ω := a • Sphere.sample ν S D σ
  let y : Input I r := fun k => ω (componentTest (N := 2) (j k.2) (tile Δ r k.1 (f k.2)))
  have he (d : ↥(box r)) : P.read σ (child r 0 d) = leaf T y d := by
    refine congrArg T (funext fun k => ?_)
    have hd : child r 0 d = d.val := by simp [child]
    change Stair.field ν 0 L (f k) (j k) (child r 0 d) σ = y (d,k)
    rw [hd,Stair.field_raw ν hS (hf k)]
    exact tile_sample hν hS L σ Δ r d (f k) (j k)
  exact congrArg (fun p : ↥(box r) → Law A => ((Law.array p).bind (K 0)).mean (Tag.mark b))
    (funext he)

theorem terminal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : ∀ i, Stair.Interior (f i)) {l : Filter ℕ} {L : ℕ → ℕ} {μ : FieldLaw 2}
    (hl : HasFieldLimit l (fun k => law ν S (Pack.boxUnit hν)
      (Bump.mesh (combine r (L k)))) μ)
    (ha : Tendsto (fun k => Stair.multiplier ν r (L k) ((width r:ℝ)^Δ)) l (𝓝 1)) :
    Sphere.Visit ν S l (fun k => combine r (L k))
      (fun k => Tag.average (one (Stair.sensor ν 0 (L k) f j T hT.continuous) r K).output b)
      (row Δ f j hT K b) := by
  let P (k : ℕ) := (one (Stair.sensor ν 0 (L k) f j T hT.continuous) r K).output
  have hm (k : ℕ) : Measurable (Tag.average (P k) b) :=
    Finset.measurable_sum _ fun a _ => ((P k).measurable 0 a).mul measurable_const
  refine visit_of_origin hν hS (row_local j hT K b Δ hf) (row_bound j hT K b Δ f) hm ?_
  refine (perturb_limit hν hS hl (row Δ f j hT K b) (rule_le hT (K 0) b) ha).congr fun k => ?_
  exact integral_congr_ae (.of_forall fun σ => congrArg (fun x : ℝ =>
    (x - (row Δ f j hT K b).apply (Sphere.sample ν S (combine r (L k)) σ))^2)
    (leaf_eq j hT K b hν hS hf (L k) σ Δ).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart
end
